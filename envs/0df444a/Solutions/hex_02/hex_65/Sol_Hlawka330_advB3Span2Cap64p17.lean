-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:19:31.052578+00:00
-- url     : https://prove2.me/submissions/ff77f26a-a9e8-4afc-9db0-c13458a52bff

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
private def cap_Hlawka330_advB3Span2Cap64p17_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_0_valid : cap_Hlawka330_advB3Span2Cap64p17_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_1_valid : cap_Hlawka330_advB3Span2Cap64p17_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_2_valid : cap_Hlawka330_advB3Span2Cap64p17_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_3_valid : cap_Hlawka330_advB3Span2Cap64p17_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_4_valid : cap_Hlawka330_advB3Span2Cap64p17_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_5_valid : cap_Hlawka330_advB3Span2Cap64p17_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_6_valid : cap_Hlawka330_advB3Span2Cap64p17_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p17_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_0_7_valid : cap_Hlawka330_advB3Span2Cap64p17_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p17_0 : ChartReplay 64 86 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 384419998641180100702960377395646130272745886742872641150013208970170621149665083082033887406317469031130222622633605836709711518137672895052584215322332057118063761675684368889905904236070445418138364092309020004545761570390111191152294195836798972622341431020919875861599880436804149866041991257471988395630723252130052659499086992063453420675694260373946452062032653419792118222469600163855932329758877982910754128662772946458523867250019607862910904056831607396415118875573346336311224521690676473838125974375270119062508141109768871349936631324346126603137503473937309535451495575698952126890880293252007467416931970312631543882398852378159811692772609664145742164953419230980065579979425638009270391079505345264036155258290732433546244489949149437316452089110631145917478593120829234173933667762491413262822257015626871111973796198071633777434825395061484169132380354298693208749610425902423118102618234754499097684039800255855998883891829618821389557548695438349090290422307469973535707547478149171263174965384131292856044456186262047822505882056564884183449210657374902944251945611268885038906748015928512962904072179838020580663281721132201510115638376488564730012734136885155681143720982726065856302863093768727531390229409192324143017256071400576454649561597481045500226092228831526334646700222845274956350606039907531688393511849698772147956980340665793455610250464733486513061882113034152503641457434952639959771914875550930028108431500112132032821936998129817665191995553365665568135478210623285259914456455055990167907635057376058054249981899987392710189056795368116669710820190284121502381104562478267724068922610097039612063599951683490653323706411751673911042862918060469230785943725004465411978606230831839973706299611374568866964061033996511108676612781483232373359697943617088654481653769901048735089009331343724732493969335597374465083045539249985947743663495851243169517012634122434652124102280534103726128416335872285506161323920938900881500633654596867712171114686079307087745744396080866221056903491816834947541878541624754290463491210954309592974269641480029983523632340342430593861524474189146763752602975736472198367384569030060468935709726826506681970394242002118884413834397055768167325949416054 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p17_0_0,cap_Hlawka330_advB3Span2Cap64p17_0_1,cap_Hlawka330_advB3Span2Cap64p17_0_2,cap_Hlawka330_advB3Span2Cap64p17_0_3,cap_Hlawka330_advB3Span2Cap64p17_0_4,cap_Hlawka330_advB3Span2Cap64p17_0_5,cap_Hlawka330_advB3Span2Cap64p17_0_6,cap_Hlawka330_advB3Span2Cap64p17_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_0_0 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1541215553936629023886539306367237101923584794608784590962467888106842569988371988090134369809097397042747674999275870750513821322073968575540049644108821532517611182035751517903075622547909212349862305480120725472626505722186074575962524260925696 (-9041182637331183/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_1 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2475963108708095653523443933133387928680006225284438170595474213643153851271548405384420549456550488175082410055066831655537807739244495972767547946994258970811388884727295679358706393816009156063834199127558011839997388399598954739905719872487680 (-44479319927323269/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_2 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2125308587155849697781155931999530027099639389555607987293921197843300898801694891414955614839380586437263451447303224018637607782769753165893600721667788863642664299758536688213133475112471842558708030831012878141553349732145735619443617021526276 (-449878533284989304613/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_3 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2547135280775487842782900703169760696191870898890669798747600513980667857375242468495527638938886764204382082218247161663381498380684161170801588160646504357515588237057188078029979165187493238519196553418502702906186052951165880987660922508030082 (-107528479853050115157/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_4 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 965951258342786361063293259705848605334998649801414070594628009347361930779551044803758083422519669339582454005441690328634958845649906424845992184553348609628788049813768325459435230407089619644187080033305460290217230550471231294105986630385922 (-11280783078922842981/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_5 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2277812198264685560760039774271273420897319450812475602794055434260276358845721287771060019192691076184495989647759073934034844820441162558582199669860558103870960047021714624262906477370141565932085825474878501340621239433566741202336777154257157 (-561353839850639493111/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_6 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2575535317981583910188074136957016879320684523483873156176430980961061297499896610242091472746135850396014870207753791654869435015338910609908313947802385372317692579941284017511962828961586525558178486957014915492592570647423494301566448200355975 (-5546563821398848341/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_7 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1115855620122437188415233753499138068321753912505502874703639017027107672694477374424635275560717103041424109158000621281551141665780716382288272395599578376582055330583843171775024259550517730287010134571380041925878579811861395710249355755790592 (-1128181177421362567047/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_8 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 898666903346802408644196352098859769148137074010663379556942162557182996368549665825311766780203452768216814534338810390282814079068652596622113237519205248483078287451615388175456914973125761556048261435765182023352822449228495731369338165698820 (-2263381025890167452601/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_9 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1487740526596481863647850422890414426667741241214161386500900010259837103767006197424643962586799006019228783410729986975731486274370436977132662800616741807684656464410977173988417964834040380006845858579066883931955015785185629488395303636312199 (-1127430089334556181373/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_10 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 1385334671658333344976525389898530796867029615629729821051660307958911088810407614989428054807226040364640642775359676080004190157966645655611391958797031315103806601336291971804475473391193210167158232460909030151059463739325166653421001114652805 (-110848647275631390117/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_11 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3681722290410833662204243887925228174542441271660350452412703917325368435851427886864696442129416157802523351502178018247210148582991882648107075083716007806904767359365283642794784523948290108832047800946308705796533619728441904881179739714191878 (-2195765645141630181/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_12 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3675046670273991309892686074057901685521504612781113828069731664426803156157747716417772985486322798611326396839562793659925280812423098856006582143899897241127756552333572675014868138141841715529133768440846307544275499354630781212266270984995334 (-137125467369817851/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_13 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 620389589095240736414720628457967435207667929183185085906156215720670408999012985897882457025366068311491608121335040698710610518182548871966927013300972828764051426958574512024984692833250436641287181837093896839021168421586736099412743628832901 (-1127713063483977365013/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_14 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 909352136006178569361264589757028786436341514936584889669832653674629726833724778701454971438527930494384128644644163006555054968956933157199505884406289557977493854075892944133192754098187286739115959838535569849721965093426083362464903015325953 (-45047293162440000759/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_15 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2476756784754128350856633748868981289126612503624611152061461471334211379867417586331090598343159989270037718121673040488899846375773553820550599072649552241976273678353389281879621789027559393456537500686714442856328155147592594126470569547210882 (-272638979744364275259/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_16 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 2833917022309835270353638633395202604443979173475562126865558262149105817084899595589516124518712362584683644865062077351920282168433368159861795151783396987304999420349516619411969964248855421170856902707210232504646912320332774379461278822633600 (-223060839496973391063/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_17 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 626794216958022190593364629479127470581368427435192187852450245035060930552555873356052120340698628504781026731904997004781664702081855878138268713927849559589996140992834709935429938516911620480073967128799885691034720605770366932126892519219457 (-112786123238795729181/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_18 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 868337491792711359591943563945024319807525927037875631102590756617531451177033873595442915691236476570658153012229445455701990953769052948512397167691997677944251027673519837989788029502179975056587003683833764002039306991244239189412848405409921 (-1124610469601874427509/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_19 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 950925721320095857637281818889693143426381486490296261074090520889119396767477143222793413687672100878248134532689077348613708000605149533542270709488025687560232859346140914365989968553656884904786090731672751963956937342393081087361645526515971 (-56425388451683820813/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_0_20 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 661214976305312648823179156093195607009544345262712571659958780200375562165609164984964281747070228239693144394799174221238547266398279428952309196755780890259444522778268234889374664078545898536884319165631724193596642962149780460097690707206406 (-1128206281556260567311/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_0 : ChartTree 86 8 :=
  .split 1 true
    (.split 2 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_3)))
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_4)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_6))
        (.split 1 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_7)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_8))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_9))))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_10)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_11)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_12)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_13)
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_15))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_16))
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_17)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_18))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_19)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_0_20))))))

private theorem support_Hlawka330_advB3Span2Cap64p17_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_0.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p17_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_1.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p17_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_2.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p17_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_3.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p17_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_4.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p17_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_5.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p17_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_6.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p17_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_7.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p17_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_8.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p17_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_9.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p17_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_10.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p17_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_11.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p17_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_12.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p17_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_13.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p17_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_14.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p17_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_15.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p17_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_16.Valid model_Hlawka330_advB3Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p17_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_17.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p17_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_18_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_18.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p17_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_19_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_19.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p17_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_0_20_valid : leaf_Hlawka330_advB3Span2Cap64p17_0_20.Valid model_Hlawka330_advB3Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p17_0_20 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_0 : tree_Hlawka330_advB3Span2Cap64p17_0.Valid model_Hlawka330_advB3Span2Cap64p17_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p17_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_3_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p17_0_6_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p17_0_9_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_0_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_12_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p17_0_13_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_0_14_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_15_valid⟩,leaf_Hlawka330_advB3Span2Cap64p17_0_16_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_0_17_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_18_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p17_0_19_valid,leaf_Hlawka330_advB3Span2Cap64p17_0_20_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_0.orders model_Hlawka330_advB3Span2Cap64p17_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_0.orders model_Hlawka330_advB3Span2Cap64p17_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_0.orders model_Hlawka330_advB3Span2Cap64p17_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p17_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_0.signs i (model_Hlawka330_advB3Span2Cap64p17_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_0 valid_Hlawka330_advB3Span2Cap64p17_0
private def cap_Hlawka330_advB3Span2Cap64p17_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p17_1_2_valid : cap_Hlawka330_advB3Span2Cap64p17_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p17_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p17_1 : ChartReplay 64 15 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 4777883932974976882102336809904948473068471682582696212514525312279238423299304619829029905935454270643695762265649050738722804645077009609799065813200960061096588633807654118346097359522910256291595465169495791161378008692888944386116712264598444485224064419255147624413424515171949052871453277229448113185640704945933695003605077417720408233834398567587104937061231539024036595907147283 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p17_0_2,cap_Hlawka330_advB3Span2Cap64p17_0_0,cap_Hlawka330_advB3Span2Cap64p17_1_2,cap_Hlawka330_advB3Span2Cap64p17_0_5,cap_Hlawka330_advB3Span2Cap64p17_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_1_0 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 1301713733395656053161156918587580709894455452185194400809514874484278721060457714857896062211311246605614707906657546001074212403868445203618257979962577074125900238176837456483998755354964831849276426614322777162535195968523103914068588861432064 (-113173020131257788957/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_1_1 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3513156396269651355545298937965670333818375853973228312968894218825900520950570861433496649379845465072607022844733747353976844947517335736325132772350797917647075313775991334111154522607508368712232067141040820359602196503262481590656909130604672 (-1102816219147138004109/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_1_2 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 1188748348288963573088671260628265069533046625050665043557100448805170585008936292759285762506320417913339118376152441469839990429290436858195666264104376047457039230379213339228303969309462934506469811150116128368110054627619770444458589783298564 (-1129419910692765454041/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_1 : ChartTree 15 5 :=
  .split 1 true
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p17_1_0)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p17_1_1))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p17_1_2)

private theorem support_Hlawka330_advB3Span2Cap64p17_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_1_0.Valid model_Hlawka330_advB3Span2Cap64p17_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p17_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p17_1_1.Valid model_Hlawka330_advB3Span2Cap64p17_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p17_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p17_1_2.Valid model_Hlawka330_advB3Span2Cap64p17_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p17_1_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_1 : tree_Hlawka330_advB3Span2Cap64p17_1.Valid model_Hlawka330_advB3Span2Cap64p17_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p17_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p17_1_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_1.orders model_Hlawka330_advB3Span2Cap64p17_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_1.orders model_Hlawka330_advB3Span2Cap64p17_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_1.orders model_Hlawka330_advB3Span2Cap64p17_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p17_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_1.signs i (model_Hlawka330_advB3Span2Cap64p17_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_1 valid_Hlawka330_advB3Span2Cap64p17_1

private def model_Hlawka330_advB3Span2Cap64p17_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2466961408163286639965195302170069384885425961476767 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 12 17758910292868515544703791820571152913047633594391272637747691498894086640780997521374777520794673605782284158759367986708111119622276010472478241591677112748577401142787474553119092736 (-565666143630991241643/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_2 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_2_0

private theorem support_Hlawka330_advB3Span2Cap64p17_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_2_0.Valid model_Hlawka330_advB3Span2Cap64p17_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_2 : tree_Hlawka330_advB3Span2Cap64p17_2.Valid model_Hlawka330_advB3Span2Cap64p17_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_2.orders model_Hlawka330_advB3Span2Cap64p17_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_2.orders model_Hlawka330_advB3Span2Cap64p17_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_2.orders model_Hlawka330_advB3Span2Cap64p17_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_2.signs i (model_Hlawka330_advB3Span2Cap64p17_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_2 valid_Hlawka330_advB3Span2Cap64p17_2

private def model_Hlawka330_advB3Span2Cap64p17_3 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1080299943486540072590875818650247316269776650833952857707304873297900103531448336283866864171019287652977109464422194717683516886 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_3_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 450006661021098128510948996007790784009157682556932097201332175687048251068229480136528492929168965973642046678743172128161614292570989618589166953425027051478871961554795664608928515349304300034470993834302705337271226794471479844265789196922880 (-225940103795583572643/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_3 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_3_0

private theorem support_Hlawka330_advB3Span2Cap64p17_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_3_0.Valid model_Hlawka330_advB3Span2Cap64p17_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_3 : tree_Hlawka330_advB3Span2Cap64p17_3.Valid model_Hlawka330_advB3Span2Cap64p17_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_3.orders model_Hlawka330_advB3Span2Cap64p17_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_3.orders model_Hlawka330_advB3Span2Cap64p17_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_3.orders model_Hlawka330_advB3Span2Cap64p17_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_3.signs i (model_Hlawka330_advB3Span2Cap64p17_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_3 valid_Hlawka330_advB3Span2Cap64p17_3

private def model_Hlawka330_advB3Span2Cap64p17_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29334082784768682719356073327375141556315284932320180402990005205164204792749812051774914566676119240446037419672019926702667629621643114720554170027220163317973426502060018969102081647479434198863872 (-1025741149952676537/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_4 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_4_0

private theorem support_Hlawka330_advB3Span2Cap64p17_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_4_0.Valid model_Hlawka330_advB3Span2Cap64p17_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_4 : tree_Hlawka330_advB3Span2Cap64p17_4.Valid model_Hlawka330_advB3Span2Cap64p17_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_4.orders model_Hlawka330_advB3Span2Cap64p17_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_4.orders model_Hlawka330_advB3Span2Cap64p17_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_4.orders model_Hlawka330_advB3Span2Cap64p17_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_4.signs i (model_Hlawka330_advB3Span2Cap64p17_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_4 valid_Hlawka330_advB3Span2Cap64p17_4

private def model_Hlawka330_advB3Span2Cap64p17_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 341582647823939033355277960948320611882535011978500882432152939338871499552595129828814085508397389064969477801349122184710461596801218749116964574491449653749194336261858649324158353958364320390626857276369680650262735430846676992 (-544092112844099875923/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_5_0

private theorem support_Hlawka330_advB3Span2Cap64p17_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_5_0.Valid model_Hlawka330_advB3Span2Cap64p17_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_5 : tree_Hlawka330_advB3Span2Cap64p17_5.Valid model_Hlawka330_advB3Span2Cap64p17_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_5.orders model_Hlawka330_advB3Span2Cap64p17_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_5.orders model_Hlawka330_advB3Span2Cap64p17_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_5.orders model_Hlawka330_advB3Span2Cap64p17_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_5.signs i (model_Hlawka330_advB3Span2Cap64p17_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_5 valid_Hlawka330_advB3Span2Cap64p17_5

private def model_Hlawka330_advB3Span2Cap64p17_6 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2203168907934077734827787251823969749813763566462413785265941231970438478894289397869447927964125810628530679411733955611174386130930132470867761738678005843161431010868327977883075530584891056014006041904509780976616890218816733884587889486356480 (-98537397573916622961/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_6_0

private theorem support_Hlawka330_advB3Span2Cap64p17_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_6_0.Valid model_Hlawka330_advB3Span2Cap64p17_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_6 : tree_Hlawka330_advB3Span2Cap64p17_6.Valid model_Hlawka330_advB3Span2Cap64p17_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_6.orders model_Hlawka330_advB3Span2Cap64p17_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_6.orders model_Hlawka330_advB3Span2Cap64p17_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_6.orders model_Hlawka330_advB3Span2Cap64p17_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_6.signs i (model_Hlawka330_advB3Span2Cap64p17_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_6 valid_Hlawka330_advB3Span2Cap64p17_6
private def model_Hlawka330_advB3Span2Cap64p17_7 : ChartReplay 64 63 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 42293670706832443292189706077586758910581334519892415225143085383202177152188980635998963714377391977077861960202474494630985866885138818949199642966799187217468331905205461440123101785891988742570908341202270389101550318148554767067501543872302586209333015878842191309141982628060166611508313799361881337170589772442537641272069131647438128842754863725433354909378644604301907091021447009193263514228511348630137863513185381905639571934001970271544919391415131132731666172612600964026806403292931527221268966071538910234173719771420810366484981620668132386894687422827442766197864381486393201902350548435643782770964194500015687340574620094522967367512378519589752871404075084220620002125579978659870801022317426950208972755693561261780658294215942976067416561507018708913839433075150261692950557700129578354724984356676831870494492033880149055881903579232653075114436801417860068815322625351103391375965652811967480371654198363769878477321669941545480748336262809693330006293469874966878763162537338491378122993983429510828913461118813057237694214238275030681801622310819905422309500613517295817489379646880735822324163791608887471293615065079434941442756543491146221370991233400601880442903783493147211039431858328054841834750012329321470978864095075148970656798283477790232001197193911730152820804328734890286442159135857383243984453581053006497177748072686823572666827705314131307018653947608899682706884952181135786244200837839984232095495234482948312557184145178559695768776580202722832325448583882575780908281123852647361478985926536056813870290118855972026301829514435739311297111569352565997322348988305534791936773716133 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p17_0_2,cap_Hlawka330_advB3Span2Cap64p17_0_3,cap_Hlawka330_advB3Span2Cap64p17_0_1,cap_Hlawka330_advB3Span2Cap64p17_0_6,cap_Hlawka330_advB3Span2Cap64p17_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_7_0 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 3074638516459534049009039432436688558231033206808430954872480614883242438777137200482623864481818294813035271045571851497228715494319765335043268343896268266900721683459577105024188152292094399537359774668669050186036064456733501428797042010681477 (-226293674345736584421/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_1 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 2618786508004792201656531956123564852013612991949931165188627120937641356062102678790487750456638938412115759993570904231334679947213128612631178453499558733436350602469290201212864942249997451734157796487658976155842478972042661633202477471170693 (-443629555506578912871/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_2 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1982699163400426276140573733534068179051145117636445262917821006629875316877697790730986915552158409500276543076420744830568911868267797958257171360461727556239859249218450110879648652934254923789923314734743119240055984985746305775213195061493889 (-1100227594356016522983/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_3 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 2739648775719869090227542969873578290274166068666219827929256010077324524195345667285098067036438796908544996883114556154860239625144955832136190369712297443852168596746709531670617050717483634348752391878075949737609314521271824438035693071040641 (-109492648533160764399/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_4 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1656348147921732890050622260862170647792106873612997771667128895750829306492811970957073975061639895836412698032979690535200647941626071126697577923776816376114049917501971025088186834683717548769620594626388987471289687146156227801603322365370881 (-2251772309591524161789/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_5 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1357811973241856910291964538929904955642422714149472729663509549165542787838742595262990654598584988302960470419750842723107160653336917118607488930804068526926043637514876055174581417046097623792214287618303435139786924709115088672267165029888513 (-1116665657376184442919/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_6 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 2545715254170598267702639373214614865872116428369275267592522895410112567673193538047462537921220842757376295183099301366514668386550989281374493110046578821669884115959492212661396333421875150979720331075530239118461658791533811740827573153333378 (-449382975468322860267/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_7 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1985815079660435097675760007948841982226614763049076788351717685483349106934802024420358338735279181135771932004381003599055712533392166774194859597385392652789593162867154829170158082651211898255709734999852825148481275089592214465784717059780738 (-2236360120498294611/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_8 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1330856446756145648635172230149903499645475926958699162702879363377820958651021704197412386013275399236139964529150779207373997942339996705043854429446317360774991318172697883450790918487327723604774615935676296245395728140265368224075680536932865 (-2253969773220161920977/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_9 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1086391044830904053961483772984133742521351110819021974705771531882956233639869690139931309424570110386395870620819846985050435540131306556618711595096555353171164041399324919305259589531047167838878343651272005876868699279525215874911554605650049 (-1113479104711649903193/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_10 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1896738533479749641697816894152698279677507153276277736472905886881997181449952970774010821803800577989772908635478986131524703322394309534408783597563544308577426267191838105179948584528458794257430966078354408563497389104753199778640415885828353 (-1120798555033943179359/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_11 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 982528593396210290145944294875664594176147395624731343964728949115429743997167193526287441751308840665024252799233355039517292511451988349495553954647062303286759260676430281812933482742683393187555205305972214841207785380896732189811870557135107 (-2254751408676556111593/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_12 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1937578038126628496839011814808566782213351775527284371336736376549085364761612168625539569252780985444254717279532227027430131740854401481880056244516457126271154609435851884454289470434099256468459516600655177627129189689130327505847302263005314 (-2244494627038848668757/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_13 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1184819012408937764577568598072380411622496283924830019324865556192803682358245223008792453672917163788947115772335654200176825850555445848016969125788136776569476733317016968157192229937925789820488229021597729292984771207390062459724185700888705 (-224599917328664243097/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_14 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 774982528757666950062842653926870847184423886678667855023961753274113775997255091434888694206402051288234402513523205929125797429030811529750319156420394540583595363112149782516233538348231594161228992449649553743048224130722108370122494996357377 (-1128727666287698262039/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_7_15 : ReplayLeaf 63 5 := (decodeReplayLeaf 16 1290943431458398547133770137502892580304856477621476965729418992516780725995591671455063623609435936033446856840527658603508819253711308959265120643773134444721022936041064661493948916525716566223327205054782467580838737391783500049203414701433091 (-1124238248813992569423/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_7 : ChartTree 63 5 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_0)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_1)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_3))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_5))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_7)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_8)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_9)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_10)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_11))))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_12)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_13)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p17_7_15))))))

private theorem support_Hlawka330_advB3Span2Cap64p17_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_0.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p17_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_1_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_1.Valid model_Hlawka330_advB3Span2Cap64p17_7 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_2_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_2.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_3_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_3.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p17_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_4_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_4.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_5_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_5.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p17_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_6_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_6.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_7_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_7.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p17_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_8_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_8.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_9_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_9.Valid model_Hlawka330_advB3Span2Cap64p17_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p17_7_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_10_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_10.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_11_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_11.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p17_7_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_12_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_12.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_13_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_13.Valid model_Hlawka330_advB3Span2Cap64p17_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p17_7_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_14_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_14.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p17_7_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_7_15_valid : leaf_Hlawka330_advB3Span2Cap64p17_7_15.Valid model_Hlawka330_advB3Span2Cap64p17_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p17_7_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_7 : tree_Hlawka330_advB3Span2Cap64p17_7.Valid model_Hlawka330_advB3Span2Cap64p17_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_7_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_1_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_2_valid,leaf_Hlawka330_advB3Span2Cap64p17_7_3_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_7_4_valid,leaf_Hlawka330_advB3Span2Cap64p17_7_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_6_valid,leaf_Hlawka330_advB3Span2Cap64p17_7_7_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_7_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_10_valid,leaf_Hlawka330_advB3Span2Cap64p17_7_11_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_12_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p17_7_14_valid,leaf_Hlawka330_advB3Span2Cap64p17_7_15_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_7.orders model_Hlawka330_advB3Span2Cap64p17_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_7.orders model_Hlawka330_advB3Span2Cap64p17_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_7.orders model_Hlawka330_advB3Span2Cap64p17_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p17_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_7.signs i (model_Hlawka330_advB3Span2Cap64p17_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_7 valid_Hlawka330_advB3Span2Cap64p17_7
private def model_Hlawka330_advB3Span2Cap64p17_8 : ChartReplay 64 17 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 47581598046297869990356012214049363508200920405540033121727841793235128307954104668654726719715217844901266024094560603025083342020962122276305754711241953497602574287479479095436855829316857853979529886787218779119303445101446684924459982340657075352423258656791552748548103048702179250084343291459114502170498106271445193050461893991523382021238144259760316203184160722217964354463243447834557407253094332757683846407402999731034551704979 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p17_0_0,cap_Hlawka330_advB3Span2Cap64p17_0_1,cap_Hlawka330_advB3Span2Cap64p17_0_3,cap_Hlawka330_advB3Span2Cap64p17_1_2,cap_Hlawka330_advB3Span2Cap64p17_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_8_0 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 2183451745537640209996905426187047591198511373990783917680031834365896582116965059653741987611170432089156561292510028221679935804401294869222675596345019853680881552419310850044552844984236697015348952849948904703752726291478490016658508785074688 (-2252861643659858304591/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_8_1 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 1675041066835576062356670677714449820079687842062651626708601912236358838175262749839199994567399367200925342688134188080109318311410831691572693136692814161947755823328595115580946978886564204376864167159560732916353210044629530882855703711347200 (-226338126703854790749/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_8_2 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3753144304644008440174993994912294011946074575575746693304070599790390463526454029539041685178048719835606453131394864320656417868792898786501977931399216212460078114999522325430137332006929786108910314290498665752052590703912195510235955139747970 (-270171775484509848489/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p17_8_3 : ReplayLeaf 17 5 := (decodeReplayLeaf 16 3622684914827890664224711482346886986154364061905351791420511704032242211130680758874725561500750257109523650239678283353276563414390013760823253531441684544570318970848987843326660111010447455024365825770473996860961569458501265172575762006855810 (-521561196408278529/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_8 : ChartTree 17 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p17_8_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p17_8_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p17_8_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p17_8_3)

private theorem support_Hlawka330_advB3Span2Cap64p17_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_8_0.Valid model_Hlawka330_advB3Span2Cap64p17_8 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p17_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_8_1_valid : leaf_Hlawka330_advB3Span2Cap64p17_8_1.Valid model_Hlawka330_advB3Span2Cap64p17_8 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p17_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_8_2_valid : leaf_Hlawka330_advB3Span2Cap64p17_8_2.Valid model_Hlawka330_advB3Span2Cap64p17_8 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_8) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p17_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p17_8_3_valid : leaf_Hlawka330_advB3Span2Cap64p17_8_3.Valid model_Hlawka330_advB3Span2Cap64p17_8 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_8) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p17_8_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_8 : tree_Hlawka330_advB3Span2Cap64p17_8.Valid model_Hlawka330_advB3Span2Cap64p17_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p17_8_0_valid,leaf_Hlawka330_advB3Span2Cap64p17_8_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p17_8_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p17_8_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_8.orders model_Hlawka330_advB3Span2Cap64p17_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_8.orders model_Hlawka330_advB3Span2Cap64p17_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_8.orders model_Hlawka330_advB3Span2Cap64p17_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p17_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p17_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_8.signs i (model_Hlawka330_advB3Span2Cap64p17_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_8 valid_Hlawka330_advB3Span2Cap64p17_8

private def model_Hlawka330_advB3Span2Cap64p17_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 138452843585763694466618875041935819100814386280144827253874673230463919460166028903194970178650864382403853393366929441104762647013261947934882337496342941510730879235464226370931240540222219037589645997542264930305 (-1004510047827214482169/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_9_0

private theorem support_Hlawka330_advB3Span2Cap64p17_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_9_0.Valid model_Hlawka330_advB3Span2Cap64p17_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_9 : tree_Hlawka330_advB3Span2Cap64p17_9.Valid model_Hlawka330_advB3Span2Cap64p17_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_9.orders model_Hlawka330_advB3Span2Cap64p17_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_9.orders model_Hlawka330_advB3Span2Cap64p17_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_9.orders model_Hlawka330_advB3Span2Cap64p17_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_9.signs i (model_Hlawka330_advB3Span2Cap64p17_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_9 valid_Hlawka330_advB3Span2Cap64p17_9

private def model_Hlawka330_advB3Span2Cap64p17_10 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p17_10_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 138452843585763694466618875041935819100814386280144827253874673230463919460166028903194970178650864382403853393366929441104762647013261947934882337496342941510730879235464226370931240540222219037589645997542264930305 (-1004510040749711334169/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p17_10 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p17_10_0

private theorem support_Hlawka330_advB3Span2Cap64p17_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p17_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p17_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p17_10_0.Valid model_Hlawka330_advB3Span2Cap64p17_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p17_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p17_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p17_10 : tree_Hlawka330_advB3Span2Cap64p17_10.Valid model_Hlawka330_advB3Span2Cap64p17_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p17_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p17_10.orders model_Hlawka330_advB3Span2Cap64p17_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p17_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p17_10.orders model_Hlawka330_advB3Span2Cap64p17_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p17_10.orders model_Hlawka330_advB3Span2Cap64p17_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p17_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p17_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p17_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p17_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p17_10.signs i (model_Hlawka330_advB3Span2Cap64p17_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p17_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p17_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p17_10 valid_Hlawka330_advB3Span2Cap64p17_10
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p17_10 p ha hb X h

#print axioms solution
