-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:05:10.546968+00:00
-- url     : https://prove2.me/submissions/f4dd81f1-3dec-4494-bd9a-e8c37c9520a4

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
private def cap_Hlawka330_advB3Span2Cap64p19_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_0_valid : cap_Hlawka330_advB3Span2Cap64p19_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p19_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_1_valid : cap_Hlawka330_advB3Span2Cap64p19_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p19_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_2_valid : cap_Hlawka330_advB3Span2Cap64p19_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p19_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_3_valid : cap_Hlawka330_advB3Span2Cap64p19_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p19_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_4_valid : cap_Hlawka330_advB3Span2Cap64p19_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p19_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_5_valid : cap_Hlawka330_advB3Span2Cap64p19_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p19_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_0_6_valid : cap_Hlawka330_advB3Span2Cap64p19_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p19_0 : ChartReplay 64 62 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 575212360617179172449928672346074120246704374704890115962902138535240014386954521353645647165065769098095306854435738183434639076830401308619542551059407420224802168435010737213282364810169613222178858221177689426057895711316472349440476825868571304286881176298691710150467196436704946039234659253519926542911760241494132614830891506488925598087488660044456070060329820187221999628464021059313099923233134468311806352750090946175626020448181567127503453822786883873175577068789263088707843943384916554786253486965491032264932583073816522879905717557924720994996852867589557841807362284063313624215588403909966732322894059585327703622045697300588488778766297052764388638329850700257581632886058087589770690759302881142218319192598908445002117498651614481095310490744517096753044209015650644625896090288798811909719125992103342373690497466338965169487542384761467171457879935984953013080621406456955758900668688470165740351175821183250489594948005491295354173532097393142219051552283822752298496370286142481889322144828400666069201327141472224217062198567652997666049606853613725014930205292446601804129184758489254104529026416626346467012964023561566976373207248876071600363489661691190942824962205218803068718568048452438346467675925585167660155858918919581761364202130681856691747102676395883151470310013277372197831647469874052036897922881106318423164792854600727879787768459972098819498364989179476245585346584349520224059297785409724974445211691670659984216479332655093362638334779717058500677992189103266400665895399204283594559799956851968671775044920940953107586473513795531454719993627430656738042 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p19_0_0,cap_Hlawka330_advB3Span2Cap64p19_0_1,cap_Hlawka330_advB3Span2Cap64p19_0_2,cap_Hlawka330_advB3Span2Cap64p19_0_3,cap_Hlawka330_advB3Span2Cap64p19_0_4,cap_Hlawka330_advB3Span2Cap64p19_0_5,cap_Hlawka330_advB3Span2Cap64p19_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_0_0 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3875146646545518782040206726545327295450542108283967052569003543600753366891664505082340334014161589055901978470802081332224666690835464456806866803619980553339644210656215906084929708953844962624238745477080873657232074576621784478963210784834048 (-1115816681683586529/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_1 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3724137191608274665951951672402211818949300223655924495916963293206829205847493728741462395717014856969681611982716136475485955102992532882875561381594926089852571721514285230076035721393645286266570908848450784920349675576807526988864143482384517 (-215241938851929616161/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_2 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3915240036843062182470537135470190996464715509756884532438018123827976171693072887022824566602832020487058575246390067800348500184269438117990378592657530844301588366282910968953704142383295310205930022736787651393406511613542319377741409062044163 (-1127361260316260188347/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_3 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2305483338143087592334597327354498474832496705398785992244556074037643233364210710387514967019460624980420441677901065981150891215144066752496831669574350012524434813272985587449353312636421477112242266550514233595220817252026158391253165996437633 (-111957638589274984869/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_4 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2913297572237964927260547211380338327108603838615060415781772606008227656759589486879695831293230338673241034144981790635747718804856289534647801658496936927298916611620724598162369183957290811817132752509566306337353004369389962590643995977601155 (-551854668112753208751/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_5 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1846824303987555087549728451485280634059549285346454989229883423597657246245030555176140240924979414025256274822555080633536841126261652324404494975938230164883920274318895710456436821307367395657756526610581764970646402135487846703081593376055555 (-2256175545561221758029/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_6 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2398692646737864174505308365164604993737098219824928109897347137519047876826862526108413242939755218033314553294827080749294227393924674224082365463741679806229972439028545715206103235047862578391880498261649102298048624234516954887782655457325189 (-1104674390470116607011/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_7 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2393081252123281991709113608977566472602518861489377468607876657291587311144636575267000512668908929286987936727226693572692260240442235782850243345178785041425648420850423889724441723502579596006887885364977383905862792373255733874574043231285381 (-1103971858900393735803/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_8 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 3433482740222719204696487059712555273346894012088660558215283681464649526636740725824007176577020487434264219062434659743921150494293099133541947997084332413535983596324193394391203119255141066605790524985464112639400695626370383873733427308281991 (-282110090719123682469/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_9 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2186805834938172981425390766754236242638983120410796845643386324132507965459626850733324693060814054794318276192530824069656061819637452082668945387287756522673519895649754408601206002151670698530598996987985451833851938510573616697660623097446661 (-2249584669053086724639/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_10 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2636456277407159371740090999296168376762455869039598836814405232624383119617084297675072927953019325681147214860624136228251556992886361522988404800611931828230086000262619290693465801562408903035948819245261211349165616698445890337097874925875330 (-2231389060555675026789/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_11 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 2296940439542656499463125926323894150968300995992353233976309137233716174826242175343796818187778111438833322960838478472866278620963680362915842906937622784224796618689077006324467253355467831024536781704547130585507455371462592541288250071814404 (-279656096519559386193/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_12 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1720374995538735675097175772414802593731806976046676677851125798488980311817687841867491728295665204154630373023339833054691669492111879949490438329205283649901260035295961272282224603560747335997010455973122330688739363041983966042218533419720963 (-2242371180242172146523/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_13 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1676502898765328131017220989449094433135135075459741791768744752067851123177233932023986798925453605276372931176413513780253161156923184072283480802856223838531939055539893557054730510447841565829043713349140324633352553932162771113264292643664133 (-2254498160309771679687/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_14 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1723227551275577224457508557485631260012919523238819957720037802041487140248799533349570588519833979838953808483848988318646519604890218729728026757883488467861707590134022857004859812759674122521412477531521932946380157044419591683754181774127233 (-1124134151279225082081/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_15 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1900718374359717872839753086043067451040012382614254434749189915008406400833281312827347840559431129974138895330469265093853860800256318670036553741516411459785267057101141038580142458241986478791722281332797497579596657952193831682160611771298052 (-451169989250908409013/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_0_16 : ReplayLeaf 62 7 := (decodeReplayLeaf 16 1444480454569673473458954803094173437810181945505063700477340773802586436940652027387145173841841100897425775459758397803094304428201797598363271581482404473321066444960548068667239229599039309732894689178124971172783749526693428564259461684134147 (-563926569858418391433/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_0 : ChartTree 62 7 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_0)
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_1)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_2)))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_3)
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_4)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_5)))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_7)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_8)
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_9)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_10))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_11)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_12)))
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_14))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_15)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_0_16))))))

private theorem support_Hlawka330_advB3Span2Cap64p19_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_0.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_1.Valid model_Hlawka330_advB3Span2Cap64p19_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_2.Valid model_Hlawka330_advB3Span2Cap64p19_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p19_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_3.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p19_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_4.Valid model_Hlawka330_advB3Span2Cap64p19_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_5.Valid model_Hlawka330_advB3Span2Cap64p19_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_6.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_7.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p19_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_8.Valid model_Hlawka330_advB3Span2Cap64p19_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_9.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_10.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_11.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_12.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_13.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_14.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_15.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p19_0_16.Valid model_Hlawka330_advB3Span2Cap64p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_0_16 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_0 : tree_Hlawka330_advB3Span2Cap64p19_0.Valid model_Hlawka330_advB3Span2Cap64p19_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_0_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_0_1_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_2_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_0_3_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_5_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p19_0_6_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_7_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p19_0_8_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_10_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p19_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_12_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_14_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p19_0_15_valid,leaf_Hlawka330_advB3Span2Cap64p19_0_16_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_0.orders model_Hlawka330_advB3Span2Cap64p19_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_0.orders model_Hlawka330_advB3Span2Cap64p19_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_0.orders model_Hlawka330_advB3Span2Cap64p19_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p19_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_0.signs i (model_Hlawka330_advB3Span2Cap64p19_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_0 valid_Hlawka330_advB3Span2Cap64p19_0

private def model_Hlawka330_advB3Span2Cap64p19_1 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 75051899415113920463274817291435043750566609865389999305173730898780983667916 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_1_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3380125913857168161197095624474622249432168283241209046524997407836507287566125696930905178100145579023600487090281008620626065748672208735137122337882463396205266446114076524151507934872359040142661721352942183964305896810387756260400848883646498 (-1118144131100672753919/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_1 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_1_0

private theorem support_Hlawka330_advB3Span2Cap64p19_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_1_0.Valid model_Hlawka330_advB3Span2Cap64p19_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_1 : tree_Hlawka330_advB3Span2Cap64p19_1.Valid model_Hlawka330_advB3Span2Cap64p19_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_1.orders model_Hlawka330_advB3Span2Cap64p19_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_1.orders model_Hlawka330_advB3Span2Cap64p19_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_1.orders model_Hlawka330_advB3Span2Cap64p19_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_1.signs i (model_Hlawka330_advB3Span2Cap64p19_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_1 valid_Hlawka330_advB3Span2Cap64p19_1

private def model_Hlawka330_advB3Span2Cap64p19_2 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1704230615289085027063806359972352557210152342632749392223588380826187411299745013308207269697595420345487075207929023160952463004 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_2_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3712144402993700746282040215659160437430550738050018906400615121913539368832946373426570878339627495888661431846462554372717063231787451188020798282352125327021475608826086144306598973850671245021541078121729779242935925406847113515994344635047970 (-534440768662051299/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_2 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_2_0

private theorem support_Hlawka330_advB3Span2Cap64p19_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_2_0.Valid model_Hlawka330_advB3Span2Cap64p19_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_2 : tree_Hlawka330_advB3Span2Cap64p19_2.Valid model_Hlawka330_advB3Span2Cap64p19_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_2.orders model_Hlawka330_advB3Span2Cap64p19_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_2.orders model_Hlawka330_advB3Span2Cap64p19_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_2.orders model_Hlawka330_advB3Span2Cap64p19_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_2.signs i (model_Hlawka330_advB3Span2Cap64p19_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_2 valid_Hlawka330_advB3Span2Cap64p19_2

private def model_Hlawka330_advB3Span2Cap64p19_3 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 269703175042272479360450063208700340955828270712935375371418926816494258658972 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_3_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3100329177910576491702087810424002074851336166652854197713328401756357168777248075515640626353974047371354782817060290940022782467499500698394493695245938876014798216310538410358186489850126381056306282857615214346936746853722649019985236398366754 (-1131760382418998266497/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_3 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_3_0

private theorem support_Hlawka330_advB3Span2Cap64p19_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_3_0.Valid model_Hlawka330_advB3Span2Cap64p19_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_3 : tree_Hlawka330_advB3Span2Cap64p19_3.Valid model_Hlawka330_advB3Span2Cap64p19_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_3.orders model_Hlawka330_advB3Span2Cap64p19_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_3.orders model_Hlawka330_advB3Span2Cap64p19_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_3.orders model_Hlawka330_advB3Span2Cap64p19_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_3.signs i (model_Hlawka330_advB3Span2Cap64p19_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_3 valid_Hlawka330_advB3Span2Cap64p19_3

private def model_Hlawka330_advB3Span2Cap64p19_4 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 112850341597957444070893953324714710382703802778743184809925862616559814130656 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 168679192170910048491705485035088346969861910052743243703356541659525120019587800388375329673665261189793450917389538997320369391075627257782734683134029882670912845156309882832665384898559422616011446976763228310842020543867428864 (-1113773255897337809181/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_4 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_4_0

private theorem support_Hlawka330_advB3Span2Cap64p19_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_4_0.Valid model_Hlawka330_advB3Span2Cap64p19_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_4 : tree_Hlawka330_advB3Span2Cap64p19_4.Valid model_Hlawka330_advB3Span2Cap64p19_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_4.orders model_Hlawka330_advB3Span2Cap64p19_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_4.orders model_Hlawka330_advB3Span2Cap64p19_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_4.orders model_Hlawka330_advB3Span2Cap64p19_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_4.signs i (model_Hlawka330_advB3Span2Cap64p19_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_4 valid_Hlawka330_advB3Span2Cap64p19_4

private def model_Hlawka330_advB3Span2Cap64p19_5 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 24007986178514915256042072 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_5_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 13930943937344345692758413782954445391004033269553086480662243701749740466122421451372762373013636976225334592783896483247109877227772939049284865609832590619485965391388762984154103808 (-223892876168541058737/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_5 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_5_0

private theorem support_Hlawka330_advB3Span2Cap64p19_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_5_0.Valid model_Hlawka330_advB3Span2Cap64p19_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_5 : tree_Hlawka330_advB3Span2Cap64p19_5.Valid model_Hlawka330_advB3Span2Cap64p19_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_5.orders model_Hlawka330_advB3Span2Cap64p19_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_5.orders model_Hlawka330_advB3Span2Cap64p19_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_5.orders model_Hlawka330_advB3Span2Cap64p19_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_5.signs i (model_Hlawka330_advB3Span2Cap64p19_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_5 valid_Hlawka330_advB3Span2Cap64p19_5

private def model_Hlawka330_advB3Span2Cap64p19_6 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29334082784768682719356073327375017996389446829205829413816700013402429954905251298762914341337233899530003548036650818172418586123924948480503823860917728804027116624043226358778255322566298008768512 (-256435286052928287/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_6_0

private theorem support_Hlawka330_advB3Span2Cap64p19_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_6_0.Valid model_Hlawka330_advB3Span2Cap64p19_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_6 : tree_Hlawka330_advB3Span2Cap64p19_6.Valid model_Hlawka330_advB3Span2Cap64p19_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_6.orders model_Hlawka330_advB3Span2Cap64p19_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_6.orders model_Hlawka330_advB3Span2Cap64p19_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_6.orders model_Hlawka330_advB3Span2Cap64p19_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_6.signs i (model_Hlawka330_advB3Span2Cap64p19_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_6 valid_Hlawka330_advB3Span2Cap64p19_6

private def model_Hlawka330_advB3Span2Cap64p19_7 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3534969630253380875823524528178937094044347000500494088663207158781888636580289399803630724112107552266419738009491293676508016738132415155052305890901519219637445432105839669522677760 (-460950197143303389/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_7 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_7_0

private theorem support_Hlawka330_advB3Span2Cap64p19_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_7_0.Valid model_Hlawka330_advB3Span2Cap64p19_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_7 : tree_Hlawka330_advB3Span2Cap64p19_7.Valid model_Hlawka330_advB3Span2Cap64p19_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_7.orders model_Hlawka330_advB3Span2Cap64p19_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_7.orders model_Hlawka330_advB3Span2Cap64p19_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_7.orders model_Hlawka330_advB3Span2Cap64p19_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_7.signs i (model_Hlawka330_advB3Span2Cap64p19_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_7 valid_Hlawka330_advB3Span2Cap64p19_7

private def model_Hlawka330_advB3Span2Cap64p19_8 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 22842925555601986458906388 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_8_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 14252105818145257345955557347752926759728737391356918077058153116752113001881749257446566095344195094215728408821068428929083339383243185643592766731773077760561359838537778011460049532116432596623638099484376850432 (-556581430626004407/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_8 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_8_0

private theorem support_Hlawka330_advB3Span2Cap64p19_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_8_0.Valid model_Hlawka330_advB3Span2Cap64p19_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_8 : tree_Hlawka330_advB3Span2Cap64p19_8.Valid model_Hlawka330_advB3Span2Cap64p19_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_8.orders model_Hlawka330_advB3Span2Cap64p19_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_8.orders model_Hlawka330_advB3Span2Cap64p19_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_8.orders model_Hlawka330_advB3Span2Cap64p19_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_8.signs i (model_Hlawka330_advB3Span2Cap64p19_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_8 valid_Hlawka330_advB3Span2Cap64p19_8

private def model_Hlawka330_advB3Span2Cap64p19_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 105223843368051604971451716960737383856759337927586606383614316273146040791750088663524944937830584415410800116247591218731075421969354836472848923497143317801040392170445755729789374473990484725726577779268136136704 (-541684570051701349473/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_9_0

private theorem support_Hlawka330_advB3Span2Cap64p19_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_9_0.Valid model_Hlawka330_advB3Span2Cap64p19_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_9 : tree_Hlawka330_advB3Span2Cap64p19_9.Valid model_Hlawka330_advB3Span2Cap64p19_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_9.orders model_Hlawka330_advB3Span2Cap64p19_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_9.orders model_Hlawka330_advB3Span2Cap64p19_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_9.orders model_Hlawka330_advB3Span2Cap64p19_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_9.signs i (model_Hlawka330_advB3Span2Cap64p19_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_9 valid_Hlawka330_advB3Span2Cap64p19_9
private def cap_Hlawka330_advB3Span2Cap64p19_10_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_10_4_valid : cap_Hlawka330_advB3Span2Cap64p19_10_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_10_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p19_10 : ChartReplay 64 34 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 9156024738857272393109155490221860462366903022111663900694496319820248971856789136087471176490972509749049654381772432664897487139120179562237205952299381172272820523412432573542000745186443542855532806031278900177073372907531150408344183911257872113764965171430404922463410130224953955734486484244452775730352673149132246957453258430595843884438474037163622910419857056791398217917385040966094058095905523464040524014041819187432859368539473551124492404544212493868708213171120477878090950915047381935711000343930364619502519067064695258418372420566089268266976512815250408276936498374998806125133868244554811761069370424801446238508791689305059944702744937846572799446576165718141303778500258919123057679349292798791667020887966895450085514033502750495915303301944702084557751748122605111657147008179651142336708411857112206237153300405469393597806069084645842017222667173918000 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p19_0_1,cap_Hlawka330_advB3Span2Cap64p19_0_4,cap_Hlawka330_advB3Span2Cap64p19_0_5,cap_Hlawka330_advB3Span2Cap64p19_0_3,cap_Hlawka330_advB3Span2Cap64p19_10_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_10_0 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 2278800236512663746251993481237356224018109109537159521834599690018599086857203661042532171493483761575453173518590366605225784209915144466180175666944514327902673306665622858460607109173215749609705115944436983476489184923790734997103477957374085 (-113087337270093744117/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_10_1 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 1677105989414464677504173052396439667223045422188244934156465399637067780415932884703123387521738271880619975379887334255859930225478196999274679446751363811314956435274352424467338164242597383472853086353341547143828623465379272707264983538807297 (-562632914527157106039/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_10_2 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 1203173842153489087269171858935222080444653755830986725780599132398626838635424747159350351141543805105275062983969234688519368734429249233954683826598520389869553769651426078296674970830553206200340778642960942025591451479200969491590366754893958 (-56016634549704401391/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_10_3 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 2044531374720275968176626772343478314362055314471957602069447694950198232518941311640446342618553764878647000750597324352780963389364822945634545787720260057361268788402709484527136789730821343638105667581619957882591558964719234751462675240829443 (-565361315204608420323/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_10_4 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 2909407489083526479684786860597096075685266793635690529657483093931472625405679689749951979692388079640125782722368976668260388485995412062512884067565563146632208975313675308850471307426096720047512943849938112774675320974425180130730977330487430 (-1088909542576625447019/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_10_5 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3373966491806383593906250619388199524871057993255350726200221001113422292270318602095214453120604991916200516450410786402293788455049776975669097923470306929459420842185677279630998664036280566687510328922369482274898940382216686669856098986893446 (-1106989108954902490803/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_10_6 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3458883551421382573767261219664456246884025309662400030122927524893509157970193598612317319547500798219204575667061425965753865263809446465217269379590034278906564505577272626546602490089729464617095574228948626411047997389148227583154543777693830 (-995957136394680249/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_10 : ChartTree 34 5 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_0)
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_1)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_2))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_3)))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_10_6))

private theorem support_Hlawka330_advB3Span2Cap64p19_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_0.Valid model_Hlawka330_advB3Span2Cap64p19_10 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_1_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_1.Valid model_Hlawka330_advB3Span2Cap64p19_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p19_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_2_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_2.Valid model_Hlawka330_advB3Span2Cap64p19_10 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p19_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_3_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_3.Valid model_Hlawka330_advB3Span2Cap64p19_10 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p19_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_4_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_4.Valid model_Hlawka330_advB3Span2Cap64p19_10 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_5_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_5.Valid model_Hlawka330_advB3Span2Cap64p19_10 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p19_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_10_6_valid : leaf_Hlawka330_advB3Span2Cap64p19_10_6.Valid model_Hlawka330_advB3Span2Cap64p19_10 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_10) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p19_10_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_10 : tree_Hlawka330_advB3Span2Cap64p19_10.Valid model_Hlawka330_advB3Span2Cap64p19_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_10_0_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_10_1_valid,leaf_Hlawka330_advB3Span2Cap64p19_10_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p19_10_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_10_4_valid,leaf_Hlawka330_advB3Span2Cap64p19_10_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p19_10_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_10.orders model_Hlawka330_advB3Span2Cap64p19_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_10.orders model_Hlawka330_advB3Span2Cap64p19_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_10.orders model_Hlawka330_advB3Span2Cap64p19_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_10_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p19_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_10.signs i (model_Hlawka330_advB3Span2Cap64p19_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_10 valid_Hlawka330_advB3Span2Cap64p19_10
private def cap_Hlawka330_advB3Span2Cap64p19_11_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p19_11_6_valid : cap_Hlawka330_advB3Span2Cap64p19_11_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p19_11_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p19_11 : ChartReplay 64 69 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 13181542697483444309166365465224375625434581432254961138910144757320608908897705748370770368925989615354581730176168803837645799493816321882394141025798747220239946902885617368277315553067901616579202510372349381639939665731085904902889488162090028319511176112859265646071566588520640650457995130147310297190710449340161923331174988734164735207495971881855484905044000932632680160271026202869839704251550885958304900801227442437495064482201526126729488950953510625214970965722980270200105895461303422032849770671018395925149934115944586547879197053078605605103888687290252954203505157851846864140790313996644203469380753762596677921388456295632266037414612976418349751673459744943327959853749467191829539507522221084972404245498857825644804330601493932486201321844638104083556076215006335008724236504987864999419359681058850701483807104363272852843318250586777493683745652916598113843083078363025529872685139689463302862364494524656169122681094931133560754723838791103152254240621380769384416851769097835448420589379847800337322349570437668557764487743455240864088325933437923437297061804224599806653299591826515822680995724398860639394460174336014908968896277018406494916101390646971008700583304254753639089829891052884618262028430567035885340643491585372039855298323219630212606177594436556610556790393885844430683169462261204958532894507318876949284420870020906865925088522641325886825358042829065182934774065638994821395811732764993888446083564129062564540443969847373770528900798209074617461531129707316527134815825996186309325886174133879609900467054519019847374859371926278541750918006804756139819210393456793219317320268265184752044337407753882996459498601650107361529878579992115937951511935068081117619457202418891346953898430856217029108882828155299773629486431674788145961233 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p19_0_1,cap_Hlawka330_advB3Span2Cap64p19_0_4,cap_Hlawka330_advB3Span2Cap64p19_0_5,cap_Hlawka330_advB3Span2Cap64p19_0_2,cap_Hlawka330_advB3Span2Cap64p19_0_3,cap_Hlawka330_advB3Span2Cap64p19_0_6,cap_Hlawka330_advB3Span2Cap64p19_11_6,cap_Hlawka330_advB3Span2Cap64p19_10_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_11_0 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 2251590700352150882443382344798700943817234223360886886404860560451810454057501034847201307361932695392096624299640953097736519385936176606970477033162867091981987549851149366664655858883834316009185884432526687768999460693882138623256775361224837 (-141007486085529059463/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_1 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1706481275825232616095483867994630653801498128814783774760164869272905984814654850022453400820446998907627122851678703669656955484295301294121067276231884479033185378095505494415441638721525279505650168900918626011791525123846712872125345021145601 (-565425833179141730427/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_2 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 2167099195502012414429781372892411544210491420510229112703492093959639378803272253488877307029394650294121134549581579918365089459859944748625195057473373630711708143173894468769640087079172540840830937348503076110353328485368838519227604144148610 (-220871438558505999213/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_3 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 2187088183674314639859647112780807995923768014778660166612849470359824297017337836916760722872405873913154520143491452555615745522164309287489865930694577665072458625728319134381996880417828193483348275265826109774935709812463319931393378014171265 (-2247109193991327988641/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_4 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 2130844523810228222646276502985214177647068637724892437572524596082795912156522233491251864309532893296519652287854496282752256723980714915375869702556736851439646175961869453403376990238173063263333298830001543792686042815785613752615553638756609 (-56048279257034593983/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_5 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1237870672926459911083093129279840437836951698415187345830477233273564818467643759463216035995002978218256073929464858057419775107793137943648781012418360042934440156601296226372366783395818526389705851353561467565423998216826358965444719452741892 (-561665725622402413449/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_6 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 968847911534451585402485236753318236548121242005175396877985504238155869643424943754943907066726432203241647610121977123150499686042847481977495434485934174973437306796570042325792217183305937654209836907287256073961930609354846242394831239627268 (-45085030360754324919/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_7 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 2291452819945984827772432589241028104130661514774286986907933572579292034956804757445006429052571525224671021386631619090627735315338286341805793869559163337549803595194320089775331557509050016313566262127804790094389988288723103826390398264127621 (-563704173124050115191/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_8 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1174023054244272170191908654144700022381194446558266564052482423125385110513762045424924260780835385761387081679786446251400592950163972679052699612874293904644060469384659054599615921606950923995382547164205545798395261473975907923172988033253889 (-2257611189008717152833/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_9 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 2098718420976584080490937156326964759736462245421380520680765736547021363137560648813974419051980394214931544216658787773545498353736716376295482504701218662668289751027874579195628090953092160478476403712447654337203302116889122282725835297464449 (-2212707399181034010453/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_10 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1557420756481449358537625594966969719877981615546153937962705484549860777857140339289365293133830006932213246625753467063634817078148860587908256430216049745053959382365408094700392710637544265424480947618963204088037752671185634877642425470521601 (-448302814372273626339/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_11 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1098742135033519482409769936040620741108422090193701762555736687165325820246138504082203047464150898089527072315817045624874608788479239174850295180525412550364872303104058153587594996494376344292839552643773501062595403563378236871802047440216324 (-1126321337837857469511/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_12 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1562292939183511286625573032399214101920800519164070871713853142809538546884894485443519772517329978646508817065446700410868627049587142631029647954806127529082952304458399985985525861615539636980448149664804743700225044525356065830012330853757058 (-88930409433532517337/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_13 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 1903143031107873890789530740972201789246313202873313696585696430525346837473066514081442082401891101074323394880115958681782012213017863933116509681797515840320467239813362210758948805002471443200700843595139641314266621341626826536944434890051713 (-440899210014896367/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_14 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 545491455588026250252509816001536473965518586701185672863359219306494231357388815157472095024825788446768388829369503010996187372664792056790119906100785660990907720459951772021868795857536454760155960294023273381489533939033944305409923199885442 (-2255191626115661997477/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_11_15 : ReplayLeaf 69 8 := (decodeReplayLeaf 16 785104157915876665715823984756795299203846543374063072477717856875914772006914612223192218175082238892318313448812102715133214320599547336219174775930132757151147104547700706622422025126734964702821217701583722900922480713620793160024107544031495 (-7015301525662251903/1562500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_11 : ChartTree 69 8 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_0)
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_1)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_2))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_3)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_4)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_5)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_6))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_7)
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_8)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_9)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_10)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_11))))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_12)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_13)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_14))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_11_15)))))

private theorem support_Hlawka330_advB3Span2Cap64p19_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_0.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_1_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_1.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p19_11_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_2_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_2.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p19_11_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_3_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_3.Valid model_Hlawka330_advB3Span2Cap64p19_11 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p19_11_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_4_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_4.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_11_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_5_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_5.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_11_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_6_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_6.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p19_11_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_7_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_7.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_11_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_8_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_8.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p19_11_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_9_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_9.Valid model_Hlawka330_advB3Span2Cap64p19_11 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p19_11_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_10_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_10.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p19_11_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_11_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_11.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_11_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_12_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_12.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p19_11_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_13_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_13.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p19_11_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_14_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_14.Valid model_Hlawka330_advB3Span2Cap64p19_11 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p19_11_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_11_15_valid : leaf_Hlawka330_advB3Span2Cap64p19_11_15.Valid model_Hlawka330_advB3Span2Cap64p19_11 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_11_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_11 : tree_Hlawka330_advB3Span2Cap64p19_11.Valid model_Hlawka330_advB3Span2Cap64p19_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_11_0_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_11_1_valid,leaf_Hlawka330_advB3Span2Cap64p19_11_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_11_3_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_11_4_valid,leaf_Hlawka330_advB3Span2Cap64p19_11_5_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p19_11_6_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p19_11_7_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_11_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_11_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_11_10_valid,leaf_Hlawka330_advB3Span2Cap64p19_11_11_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p19_11_12_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_11_13_valid,leaf_Hlawka330_advB3Span2Cap64p19_11_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p19_11_15_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_11.orders model_Hlawka330_advB3Span2Cap64p19_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_11.orders model_Hlawka330_advB3Span2Cap64p19_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_11.orders model_Hlawka330_advB3Span2Cap64p19_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_11_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_10_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p19_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_11.signs i (model_Hlawka330_advB3Span2Cap64p19_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_11 valid_Hlawka330_advB3Span2Cap64p19_11

private def model_Hlawka330_advB3Span2Cap64p19_12 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_12_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 138452843585763694466618875041935819100814386280144827253874673230463919460166028903194970178650864382403853393366929441104762647013261947934882337496342941510730879235464226370931240540222219037589645997542264930305 (-1004510040749711334169/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_12 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_12_0

private theorem support_Hlawka330_advB3Span2Cap64p19_12 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_12.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_12_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_12_0.Valid model_Hlawka330_advB3Span2Cap64p19_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_12 : tree_Hlawka330_advB3Span2Cap64p19_12.Valid model_Hlawka330_advB3Span2Cap64p19_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_12 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_12.orders model_Hlawka330_advB3Span2Cap64p19_12.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_12.orders model_Hlawka330_advB3Span2Cap64p19_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_12.orders model_Hlawka330_advB3Span2Cap64p19_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_12.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_12.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_12.signs i (model_Hlawka330_advB3Span2Cap64p19_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_12 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_12 valid_Hlawka330_advB3Span2Cap64p19_12

private def model_Hlawka330_advB3Span2Cap64p19_13 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_13_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 138452843585763694466618875041935819100814386280144827253874673230463919460166028903194970178650864382403853393366929441104762647013261947934882337496342941510730879235464226370931240540222219037589645997542264930305 (-1004510040749711334169/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_13 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p19_13_0

private theorem support_Hlawka330_advB3Span2Cap64p19_13 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_13.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_13_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_13_0.Valid model_Hlawka330_advB3Span2Cap64p19_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p19_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_13 : tree_Hlawka330_advB3Span2Cap64p19_13.Valid model_Hlawka330_advB3Span2Cap64p19_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p19_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_13 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_13.orders model_Hlawka330_advB3Span2Cap64p19_13.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_13.orders model_Hlawka330_advB3Span2Cap64p19_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_13.orders model_Hlawka330_advB3Span2Cap64p19_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_13.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p19_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_13.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_13.signs i (model_Hlawka330_advB3Span2Cap64p19_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_13 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_13 valid_Hlawka330_advB3Span2Cap64p19_13
private def model_Hlawka330_advB3Span2Cap64p19_14 : ChartReplay 64 37 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 5607418603036222391242755084142821177995660526199060228260497851781440559330427258518678468955476367979877292725135465130035180323111509397128534444289055307164508746143876559279537215808339923029563995278815344146936899743933372521126119808264311050154130888380823511925658104913010041846329478758083426489359242564511379516649810808670800720000396162549204222952820645641413197819301838906545851409615052414361008306894772038196598088469402290217228306882344133522394544473655877344236105354162727064405243154162628422533387806510533809000223100468123335124727148780831058828243008460844400628461970636828296369649667562461763287723216431833760291629443961860300804249719353848606404906956294911534264698662526955876900568703644980711956594526396819473179318949012081171500561028311030654941701914929899364367525006813183168010358203087605710470867852924113208834765322712578576919820700077938234023790710057197813590734293567265259477569271854449769132001 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p19_0_1,cap_Hlawka330_advB3Span2Cap64p19_0_6,cap_Hlawka330_advB3Span2Cap64p19_0_4,cap_Hlawka330_advB3Span2Cap64p19_0_5,cap_Hlawka330_advB3Span2Cap64p19_0_2,cap_Hlawka330_advB3Span2Cap64p19_0_3,cap_Hlawka330_advB3Span2Cap64p19_10_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p19_14_0 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2042618331798255471570183145112473461654740085680442881465438788120842376593606962119480621161330450166179651303780974877548597315341641851338032275012867456777851141215822125717988717016740892390611279358229568086304763925583895228338484630085761 (-45120500684144494323/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_1 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1724879786273704976226016261173169275353656803150867849626127877626418318904365639106577726903503217891422563236863459895758010885512178752810960525942562842648994392646373866469535970116341008888648318619292828083884272156481189946948279055425793 (-1128268559672940261807/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_2 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1617012072154017526313182225606545250782352988689382372168515880194779985041684630003471807262567879869436250335832689488443894254659229636810844085327484581346060097531319192458261335469985684158102596188981369630988156534680470303556355400114434 (-1124331704507836104039/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_3 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2600219317628713034847260410357320663158110745371295375963675439687682161089699824618109438811251619573149277129909689104929024370751164495601877754053234798940647573160406566393802475296247410712493945186076932211640792762691404387882123027574914 (-2133288723039879502689/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_4 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 1812328868088002543189166795095935649774505524251644729269064132145702361392485541105772681076307788575378778228321448695785101019621322759032364063456780470496273054695317004156695572162434507921950981873415877943973920307829773052523471166112005 (-1126365202756050527223/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_5 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2347694708618737949063899214112609165774602978152120848293901275762215845008228123192249785003182211959535300164823576040868662321893172512993878546476591099940060831102227077614094949627613382617890322425157264921986918274806839996196407731363970 (-558056351881639299903/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_6 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2030680111504919528926994116154369342675569990358094470825984981074614935226400436405820910319174057422064594570919445292442374494151189971677410562885520338964091470314915132993205924176601813288604774024018935221096654942414911428170530884198530 (-2203936444627271880771/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_7 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 2033952153071610460345355689547215107730721412219503876974327767470393218115828862402063685312927300845064671327876137284764150622492326941652941146034961336495700501214469239657064529553123870969362165143931910826819543949180279911319254279721090 (-1116569824899606687507/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p19_14_8 : ReplayLeaf 37 7 := (decodeReplayLeaf 16 3632411385990157976820143790132133671138916942790236305795896050265797516913662656558021704663319157728347276577892036842182414351717028725965986056513387224732341729835474594169386273930595615641262572316935979419739529082823266547728456522252418 (-212515436931943762737/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p19_14 : ChartTree 37 7 :=
  .split 2 false
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_0)
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_1)
        (.split 0 true
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_3))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_4))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_5)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_7)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p19_14_8))

private theorem support_Hlawka330_advB3Span2Cap64p19_14 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p19_14.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_0_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_0.Valid model_Hlawka330_advB3Span2Cap64p19_14 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p19_14_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_1_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_1.Valid model_Hlawka330_advB3Span2Cap64p19_14 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_14_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_2_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_2.Valid model_Hlawka330_advB3Span2Cap64p19_14 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p19_14_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_3_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_3.Valid model_Hlawka330_advB3Span2Cap64p19_14 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p19_14_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_4_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_4.Valid model_Hlawka330_advB3Span2Cap64p19_14 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_14_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_5_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_5.Valid model_Hlawka330_advB3Span2Cap64p19_14 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p19_14_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_6_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_6.Valid model_Hlawka330_advB3Span2Cap64p19_14 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p19_14_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_7_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_7.Valid model_Hlawka330_advB3Span2Cap64p19_14 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p19_14_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p19_14_8_valid : leaf_Hlawka330_advB3Span2Cap64p19_14_8.Valid model_Hlawka330_advB3Span2Cap64p19_14 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p19_14) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p19_14_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p19_14 : tree_Hlawka330_advB3Span2Cap64p19_14.Valid model_Hlawka330_advB3Span2Cap64p19_14 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_14_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_14_1_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_14_2_valid,leaf_Hlawka330_advB3Span2Cap64p19_14_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p19_14_4_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p19_14_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p19_14_6_valid,leaf_Hlawka330_advB3Span2Cap64p19_14_7_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p19_14_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_14 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p19_14.orders model_Hlawka330_advB3Span2Cap64p19_14.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p19_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p19_14.orders model_Hlawka330_advB3Span2Cap64p19_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p19_14.orders model_Hlawka330_advB3Span2Cap64p19_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p19_14.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p19_10_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p19_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p19_14.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p19_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p19_14.signs i (model_Hlawka330_advB3Span2Cap64p19_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p19_14 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p19_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p19_14 valid_Hlawka330_advB3Span2Cap64p19_14
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 15) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 15 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 15 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p19_14 p ha hb X h

#print axioms solution
