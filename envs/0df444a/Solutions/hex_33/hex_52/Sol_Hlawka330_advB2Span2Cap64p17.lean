-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:18:18.050331+00:00
-- url     : https://prove2.me/submissions/45618cba-ba07-4245-acce-c34b259e4638

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB2Span2Cap64p17_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_0_valid : cap_Hlawka330_advB2Span2Cap64p17_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_1_valid : cap_Hlawka330_advB2Span2Cap64p17_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_2_valid : cap_Hlawka330_advB2Span2Cap64p17_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_3_valid : cap_Hlawka330_advB2Span2Cap64p17_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_4_valid : cap_Hlawka330_advB2Span2Cap64p17_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_5_valid : cap_Hlawka330_advB2Span2Cap64p17_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_6_valid : cap_Hlawka330_advB2Span2Cap64p17_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_0_7_valid : cap_Hlawka330_advB2Span2Cap64p17_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p17_0 : ChartReplay 128 70 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 537702600861597382143767361299783286653551182687857843034740088933024326384089870889105611813321311484958363045488618122856367534390662036212963348687390804783042104261952493321790500783284544298015061421618161505857655265274930199970165233536008982248374199342310169834101615578854978750007289597468377020852252246004294315645391045506595669842885972938505285077881972954726063583903821598115439586291075596320025624714149960801193192422304759536519924290718576494735661300455358479558349140848196054429162701947449500911411700732926548858606130131779016759294023480548916801262981545611054818208403166021097995360551835375908261838648860070383682685658820798574797520067996823838755870035149306925713500502908780251106083362212724110419133917257230093283837325863254335766306775969633537540540588376511676774870207334290870451936000506826397846840178489260575222519528478342970260150002600453332241788855545963366108385002206695821043432306440228833059036561061430468398161651596338713010629367118477109289873680273343653234049880362703329211371800008872799243927762008374356717648768675112830204888933721907349079751350913840804678738688630586171541140635363651933670750711930609958392658013597541665233386129101219175784581811961027706205945918194812376642354027935479672907193092498056062288471644487805698133619715425439045041602132464065722987674625295731487327060579243371848765019919748056758866230766063852919084479975537813328261868186161143894699844267833538966871578868133306638585480908143081947050035842581449836843858823297461205049589462931058903757850899401473644177623922127643140190340548600151656372947164173482891354091645087616545204531442644001620704852007918248027623657858322884669315895015304995534269688939616265123735136863986981407101590699288879491513368810644043728631668108815857 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p17_0_0,cap_Hlawka330_advB2Span2Cap64p17_0_1,cap_Hlawka330_advB2Span2Cap64p17_0_2,cap_Hlawka330_advB2Span2Cap64p17_0_3,cap_Hlawka330_advB2Span2Cap64p17_0_4,cap_Hlawka330_advB2Span2Cap64p17_0_5,cap_Hlawka330_advB2Span2Cap64p17_0_6,cap_Hlawka330_advB2Span2Cap64p17_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p17_0_0 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 211722638709793105847921525829777032983836173374146407107057938699701794196372887754772087788429177058799141560536012484927985416541111562354585881651901274270578536997050002775354062698729798714136116063339611417923097544742046791664914348187904 (-435053331684088060773/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_1 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 467649497896419659154927838127193462232928176808475604951983331464576747770818689115464329275227789044058132065719987208468294955867984283263653450679944498774813584474000014983983610673590573619319460433768380902880325110207324477676312685744257 (-5380135514045158167/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_2 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 700138546820787627154447913844020287926291988059981061929449998086940240892043877959587955875213771522850427904913505734541905027514297204073277201832908121903412685633223342329791736414808880092360443210536499145349004620627414115022715424588035 (-1099198516662519660009/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_3 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1958501668337584204717734944132408545607595908660433010875080934273452072685866087798906380458613573295220601071425258165176400883058542328298146185421985050704628306031514304383560553372099123722524996279129941108161423177968152796173656148783364 (-1085835811263452163363/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_4 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1329579834555426021564716261033880096037975457310007088487848495888347460049197119425887156130741022558435626844710771200959747261736232701100507603949101847474945144425234667970140685136275525345179602099637970341606879842049867806096401870856452 (-5494820964235333599/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_5 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 988887821457598705558407289244132323856711242337318856263478810759887858252655529681292273890955229583329400482742468540609338997155182989526256081762673646395501107656883101317996090147382304557502591057863016515057080493422159334547153587855494 (-1090621410604937859/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_6 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 212236153961919302063399985258626540252276548775497546399016652309871056105552246371952574012252773771834610758257159126418551243832788544363385369138369377611885879931738374500031006471771140881144828404010133018713939419103788357350155735408896 (-215395446699998379393/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_7 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 898414430440950981632934532946411578694514167822206149383596493341922048406331683083416250089398954509750626572100962401413631996376092416177969518679529089722853971130176443372320160560679757034386625777895696097480004361380587975888771045294339 (-2179778727451261354599/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_8 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3396613543278923986505892861975283183372715360289390258031550647616638747921268209528173646653119915745902314840365688784716898850885425406503280246297911482178220408326505444674985557607845521955781015081313540729323556133663314620272701475528961 (-122253377650952855661/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_9 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 864477310515495934123453471367034800398342083917819585043088601477710042748069522191005636126880867861661205874983986718090618653570033371098611042941089390878754111396336874438302925728848758389237598565986545377400478458159531485679505580609665 (-216712892690363161743/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_10 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1142114912132402213392362480890429791499624182193715211330251472009439702376557069438902078479789777519083097476955677335295385114613922849100697738587374277215023413775272764683141744846516971475507820763320510373338566312446564276587482530881796 (-2205571808540586039429/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_11 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3309902605452960720551693539407512285668375685301141502393145720254997868394718830822521380433134734056236327460636878271996676193332110139410330881025499746701211581889214713499633517331735170157763239842947383403586238953225002081512563711656196 (-2382648259845861981/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_12 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 584521974803740878672675725455179123526547836439240288609208808795319461474593752021579895300648680536250822067531742544269344295391190329357789801388589430535516397809887785781014840545603798049099519276142811837191365335831373525647230789730819 (-1101631594911202091907/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_13 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 443123707310483706027055724600032238396818158711724030684224812929991319675227273540012425507611591174613605778163426859367981875440386019710494183903141650226690712816994774157021618170521486201119750490583972131657490886870275092949872859746819 (-220764217027822472037/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_14 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1622685692887663138294349630085414223520469154428976250751095155883917205164603130058837876089376298981243080078264366461611218416721563603035295126015159348054052389335163151531362627419867952217520461596029794130652556110778066630214347134534148 (-274439983050886331589/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_0_15 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 1464731917669477300729535014604920512165162265999053110392935657671012443940791725428636600644105126878824124062260133544948542444755459909756033749479210845612561148800899021533892847921812112467696748508297375027913853513623388192769306528530566 (-110126796050471275791/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p17_0 : ChartTree 70 8 :=
  .split 1 false
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_1))
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_2)
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_3)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_4))))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_5))
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_6)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_8))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_9)
          (.split 1 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_10)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_11)))))
    (.split 2 true
      (.split 1 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_12)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_13))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_14))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p17_0_15))

private theorem support_Hlawka330_advB2Span2Cap64p17_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p17_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_0.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p17_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_1.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p17_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_2.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p17_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_3.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p17_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_4.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p17_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_5.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_6.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p17_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_7.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_8.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_9.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p17_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_10.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p17_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_11.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_12.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p17_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_13.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p17_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_14.Valid model_Hlawka330_advB2Span2Cap64p17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p17_0_15.Valid model_Hlawka330_advB2Span2Cap64p17_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p17_0_15 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p17_0 : tree_Hlawka330_advB2Span2Cap64p17_0.Valid model_Hlawka330_advB2Span2Cap64p17_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p17_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_0_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p17_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p17_0_4_valid⟩⟩⟩,leaf_Hlawka330_advB2Span2Cap64p17_0_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p17_0_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_0_8_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_0_9_valid,⟨leaf_Hlawka330_advB2Span2Cap64p17_0_10_valid,leaf_Hlawka330_advB2Span2Cap64p17_0_11_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_0_12_valid,leaf_Hlawka330_advB2Span2Cap64p17_0_13_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_0_14_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_0_15_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p17_0.orders model_Hlawka330_advB2Span2Cap64p17_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p17_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p17_0.orders model_Hlawka330_advB2Span2Cap64p17_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p17_0.orders model_Hlawka330_advB2Span2Cap64p17_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p17_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p17_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p17_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p17_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p17_0.signs i (model_Hlawka330_advB2Span2Cap64p17_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p17_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p17_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p17_0 valid_Hlawka330_advB2Span2Cap64p17_0
private def model_Hlawka330_advB2Span2Cap64p17_1 : ChartReplay 128 12 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 18046552903005497016957313414709462435759740364784625976363905941690101238174881128723984335640704724347024782152219645571317318169875597453946988668767633881108318132618136692706253559629388382176975077311067605681437945130271516187031276113719892364540935131547618457418489846537762136825241587265674398733473 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p17_0_6,cap_Hlawka330_advB2Span2Cap64p17_0_0,cap_Hlawka330_advB2Span2Cap64p17_0_2,cap_Hlawka330_advB2Span2Cap64p17_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p17_1_0 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3152852476425087641594592251717817899791004302069677352092611162758690180624127314957198342022931391567110497303505948095708429664743640254519227960657072023637257773030180990557024645607275825051301965247541770611117699675881248832361071138226432 (-1094961761036566781031/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_1_1 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3019161548020572246592396212173099646187288970619656276922546953697347478062730998352750607327019520594243631417753994528427321890965752772107250239616110021624756935406688459819860044351972579773588849401045897656529557260156416146885683124805888 (-1054157258786600709147/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_1_2 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 3174240419234794536072248078577706751704680660946607290240365922599470532366083605498609318418498132948008150826942276620508283688483483781159837574252343906171220337073002486008969760719181711476836683148337549750217095679570185272430869050245379 (-270272437971739531419/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_1_3 : ReplayLeaf 12 4 := (decodeReplayLeaf 16 1675458234488533370000767726844316335734988281447848163322438362667629683516262781670122540325399167747855662161980516369525830893091810480132134504063382017245379589185411884081899093300332942908847050051198066876170423030337054416498982919877123 (-1102279860498848398713/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p17_1 : ChartTree 12 4 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_1_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_1_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p17_1_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p17_1_3)

private theorem support_Hlawka330_advB2Span2Cap64p17_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p17_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p17_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p17_1_0.Valid model_Hlawka330_advB2Span2Cap64p17_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p17_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p17_1_1.Valid model_Hlawka330_advB2Span2Cap64p17_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p17_1_2.Valid model_Hlawka330_advB2Span2Cap64p17_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p17_1_3.Valid model_Hlawka330_advB2Span2Cap64p17_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_1_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p17_1 : tree_Hlawka330_advB2Span2Cap64p17_1.Valid model_Hlawka330_advB2Span2Cap64p17_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p17_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_1_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p17_1.orders model_Hlawka330_advB2Span2Cap64p17_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p17_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p17_1.orders model_Hlawka330_advB2Span2Cap64p17_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p17_1.orders model_Hlawka330_advB2Span2Cap64p17_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p17_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p17_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p17_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p17_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p17_1.signs i (model_Hlawka330_advB2Span2Cap64p17_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p17_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p17_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p17_1 valid_Hlawka330_advB2Span2Cap64p17_1
private def cap_Hlawka330_advB2Span2Cap64p17_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_2_2_valid : cap_Hlawka330_advB2Span2Cap64p17_2_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_2_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p17_2 : ChartReplay 128 12 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 17168742124226621063518446134126699208682908162819023497647561679752082000779669359716648545111387580105986016725686258522546586567887174342980865287187281314603886451728626291203854582191397948057202528316488090290567348109894285777913372609267073146711134443124084605067462487019525767061856815705650655551629 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p17_0_6,cap_Hlawka330_advB2Span2Cap64p17_0_0,cap_Hlawka330_advB2Span2Cap64p17_2_2,cap_Hlawka330_advB2Span2Cap64p17_0_2,cap_Hlawka330_advB2Span2Cap64p17_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p17_2_0 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3154831834834397820592112400293756152728671365190329499438033943528611345641730709031637770397644036272585094564975470890569993853217813231703794821671762377324859747423656097065157370578145723169018252585316953104991217643783837653395657286562048 (-87596849461429092567/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_2_1 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 2844590976647924277852485455364576444444469696934181736293256639554157279980312447668831303092504897244999889043129720824215497625531877557726763468688274431048852572570078325853417834806779024085702440904476500496656327249311889140351853823234304 (-1052763632781506389677/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_2_2 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3170373882506322461553540021103147185324395763489919951981867038463623646700140786207244912890522014217715399789201229783728909066515519990176633670841086829875785330253215642994311571362123920091598454515337104811509174983437773302663497459867908 (-8441745086518411593/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_2_3 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 2354042215561006210695680815244395338467916969276819467967745056198674368418205952886601883319113014989546408609682791346397735957902337395202337294775905228716109389859981439891923723340468108818493358787293872975253531417997220792658135139123716 (-1098552966412538316741/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p17_2 : ChartTree 12 5 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_2_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_2_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p17_2_2))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p17_2_3)

private theorem support_Hlawka330_advB2Span2Cap64p17_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p17_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p17_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p17_2_0.Valid model_Hlawka330_advB2Span2Cap64p17_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p17_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p17_2_1.Valid model_Hlawka330_advB2Span2Cap64p17_2 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p17_2_2.Valid model_Hlawka330_advB2Span2Cap64p17_2 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p17_2_3.Valid model_Hlawka330_advB2Span2Cap64p17_2 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_2_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p17_2 : tree_Hlawka330_advB2Span2Cap64p17_2.Valid model_Hlawka330_advB2Span2Cap64p17_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p17_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_2_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_2_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p17_2.orders model_Hlawka330_advB2Span2Cap64p17_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p17_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p17_2.orders model_Hlawka330_advB2Span2Cap64p17_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p17_2.orders model_Hlawka330_advB2Span2Cap64p17_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p17_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_2_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p17_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p17_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p17_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p17_2.signs i (model_Hlawka330_advB2Span2Cap64p17_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p17_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p17_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p17_2 valid_Hlawka330_advB2Span2Cap64p17_2
private def cap_Hlawka330_advB2Span2Cap64p17_3_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_3_8_valid : cap_Hlawka330_advB2Span2Cap64p17_3_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_3_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_3_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_3_9_valid : cap_Hlawka330_advB2Span2Cap64p17_3_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_3_9) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_3_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(38116687/100000000:ℚ),(27118007/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_3_10_valid : cap_Hlawka330_advB2Span2Cap64p17_3_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_3_10) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p17_3_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(6788577/20000000:ℚ),(24557683/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p17_3_11_valid : cap_Hlawka330_advB2Span2Cap64p17_3_11.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p17_3_11) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p17_3 : ChartReplay 128 116 12 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 442995785971482904871480630221210888645891002495497163507694865181508165829086201888526401232786569507765802415216268085281344759279748641026944176900003016947487475053699523483911441286663358848559392984477772653376133809410147806350695906504265738543052911360178184723682851812530892821079880840837976065224674772718833533326786890966558732309947022552797944855732435878037064118971085363512120899374129056325304238662968073443273436786085073977104447608904288974286276218993602008071401797369820923418994403082156503821195809654574723051145960088210917426014471832522181091530602368848783317976910695107254702799644424347869199999386386047813304019297716180838184445297227943676768749473051482018708725336216863296968899740029087866526279353721436279535652591853378770791875912060189369004357446310851029312181624693731916618105767853024129223759556269408665561190364708978385881298217298817277336515861052980450962752494981496429591647039920844567618942984987821950429467305610301894564672892005924246906190879453170191741300359821876559605154649151901727494568570780137484261297278037944943448846599212652983161143349606328475657178842164801104186432434798444377372026128092330009850478588335105713061548546110739060225381921580069750725405915982764755977125874140181626038612315352950757149123191166681248453361718495890839902683177338758213626354990232026351514696981137182822389433043123967884838331279029294077759928926587296083326626320750230086924254551352319958629367929090751838254729167433470569401668641393250318765887084099376264897202677498124435978504919973952220159047919316732362769797118795324807697940368395746598872283572798777632787311163071464582625724955803266764717052675317487750685933531725941452291057645645349237690935645428228554931457694834983280182038293598607360257047067570610217772914252609044082363564783216639110613742241402110000471241239859182117301717024418084139046198669234335577605542577930666361759867779250138694285600982200467260805337962813438910152468864204561149223201374884493652353055117829245730205740245454746017988632973203293073575260333241765991650243294365520597231993822644246823326444063086477088519451234612275212430375306068811936953569998450548849685865363365579634033840928999895102906437279960529511144382631235953438706915911675829290478927185278437847925407709001235095738210293579544953571261297407272840284920974384417735168986563105428994868502881038310421247946966975757232500800973819022250012880460422849205981536139814128442947754866677014899107741345226209522225190366595092048469482876617338591979704637071093140073735308294430325253759706549636421967098170770973591739586231929018408920425138842982619613285225260020285046948454257541372201617484991201688305071184711806658194336016123788235198381208283367918433456618646935393320377393954807992090586497526036884170272534573249046321521798001731408849368639763112996966190790708854609151554497943723073007628498632768464532918042474120376735228381756535133696060401934980728 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p17_0_0,cap_Hlawka330_advB2Span2Cap64p17_0_6,cap_Hlawka330_advB2Span2Cap64p17_0_3,cap_Hlawka330_advB2Span2Cap64p17_0_1,cap_Hlawka330_advB2Span2Cap64p17_0_2,cap_Hlawka330_advB2Span2Cap64p17_0_4,cap_Hlawka330_advB2Span2Cap64p17_0_5,cap_Hlawka330_advB2Span2Cap64p17_0_7,cap_Hlawka330_advB2Span2Cap64p17_3_8,cap_Hlawka330_advB2Span2Cap64p17_3_9,cap_Hlawka330_advB2Span2Cap64p17_3_10,cap_Hlawka330_advB2Span2Cap64p17_3_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p17_3_0 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 203976958538062172704648867951999803774730570218436210050056071263630848642856153736448192574220417041314141420708818678895174289419869956628966416592564054843136245019428649582060087759725318979892435209269551215035424546761511791514889929842944 (-216523717162131947889/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_1 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1159173985181670592241240097149239058353494748808138761152262817322937749156661757643011844317107655318221701271797850972504356366059722287123069734227886105168977154139448582620324221306589465675465880734192509410762629054301297468818630950256770 (-541259889283221186657/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_2 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 620791232777096576729281867691463589405618795437470760019436821824295012771839734013503737155808023006882173396113392696692557227990376189390804479580255207128664138248783427196952553905727249353891104240132633270945775305379154522569245849633027 (-1093188318343354353579/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_3 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 630792967910170766692694033396283805210988020577297388294473794910223242653418138011804298677278955458983419567629850151673775467153573667563815912265164919170457869043507012467851050901959588197483109569172753461159730858622032491415059397533955 (-272901892495987520367/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_4 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 851134144790538170139462150420342143431954324827366657648111801332906908728497964341217524368468733001042580427952383617980616569770453930460014847617909863050684595932863773759378913560361948883625263634562882200092227217038554979205593393627266 (-1103601015062244325011/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_5 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 867343332515858681884923140917973801992565281062989527910623710503817107913972169826381320654224826401339708139801403331214194071121246479900617330651980687263470932281950137821142590327884028791069008931832012221153446470697931096054605142626563 (-54887556620637949329/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_6 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 818572224701069783431268169633032345912516309220427681885610452455637509424287664807285612168052296183593963388679452299502365849396358878250834752839561647454659786004399729810801379316335768955905753546097995929754322879509322650130430091284610 (-2205650054110950440481/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_7 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 907414635015593426678700999589291515138816920506191607144269016709545439046291125367056498447741695493370397836387024435479191928230328408318114267718344335936924585660475263593778595741164228235504809105883883636701240524274292187219211552862338 (-1100119425400754714703/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_8 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1904335772189555995047919662602912083062383426209757369493119797598102000403824579578076337573128094176073985284777502639131275751357567692699297871213489325669050617712625473369576222285810046602741822649897451747462121696268802372352486260232322 (-5387280426895805817/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_9 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2262725320718598830456574464341066467171542138303732336537502262562382220058305971574431159611728357971720405900966357909169800583573232753271235315136797880729421669429925854289035044618169915159145726191098577953043682224292205856299314573885570 (-21721123740118209/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_10 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2139842306020253024740320003511639475240934172962682699225390111766031313220436408154550006588098200600665038140282890103483061587028211260216921614811699027808534538764404010652152333233708959867227318771263856626325247918875860204036904420257922 (-214915187320077891237/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_11 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2775432258423016238091960098518988189975858483533511482924726911836824747909870779924359584714804545375351605718912744942684771544315120432848392627455188091781409800201913041335957905782327170893398861456015428004549705605694562637393726856929410 (-108020960242518207/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_12 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 385357656401190657994389224425059306888584514020846643602900809963339583444634298157386705522548831659243526886757733476014379323587368082576833839373505087260259661972685072781536290275824323555278709088609786508340374927386008745227042979209349 (-441529566680750385921/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_13 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 419642841470656177082413480552812693614991694963146046977668694244696154512818957501500256658694111557542126773615992147008306707053058452140644307987700830687291226553593213971333047036289424061921810787311752521270228437536697637538442903191685 (-5517180355535950971/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_14 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1711513256451301477941220765837160132507509481338550063431380395629782213151528116108602245688099539577082562128758487507581083405943859191812023757320297928298155135751192541030620973058319171530569193638980598074753390902913280929811746333245696 (-2201716243334624257569/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_15 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2119635122703793010302298164153757738088710338680657875327951250920219179449529056744059577128406716760805173807321795500665287539065956039028485550396417077235908154710510350110447898521872456919611234775621060954894069516054607011770656596897922 (-272751837608338052643/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_16 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2580823600412416608958773303309511064865714927688852583331367368921254408809430775825429183724295739153620305291621121415025585016756846833211386245299420666933447580456304162625918117370706438779834155269769677032329978867387344401885083056144642 (-1095035809310102155797/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_17 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 698458441606084641729001280425745149245588320090670397843678728008273691029455799286352943625974258656748162785302451558272878926380851631951876684798811007162236684508900536127161622898069144757796744585752663247182529272288384135583192923947269 (-2198846696475431951661/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_18 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1906149888866200796684632027490915589371178597024423185710812314269724163169734868151888759437293888417218259412302607048275921469703701248445292767779933239079901486891377912890073881810798347712750194603244448394542021700493922796445835453726976 (-43572905415409469751/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_19 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 2566101015248589233028941210604795316628109497327687834776750251747722071067311768613674015367839423678914986940893020100654780818246017526786113669485266607604637764328553136798188601358547528644029599821991884749282124879758298921242289172316418 (-1094165556652968034653/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_20 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 635997952254455420569254417502427155972343708346748611946449934473638963348146226846154277605292064265096539939861581879484897966100576494687589423516705512821102496253332842773705171662442035480580768002742580237513913961521242689358117490323718 (-1101579788621795793129/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_21 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 627121705026242816939948493761853994187800098068925512788937886882274442830960266226767717576266054147197849944922644625625617310088346152957657404513840092152460707154066654787405904259153456111112082966224563394780779570210129703060436615508224 (-2181105774477289562139/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_22 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 637971111494097341202521140939471554013433916598929404008285538100825089549306896013943306185455428838926625970900131834420539154919130369945567690478679053997449189024300299535259149827128854499684877020346829591616152463323888909905983070273666 (-1094045457854060096019/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_23 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 724957287243937184113680982448330388672064825355171743558455836820495175516922604597007631553686284364752335283665619827941744785572187012907139309456701152770409482643816848475954169218621224464024067113764178803624852379142380680462284689776898 (-220385280588828543543/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_24 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 606153768985013208984101114621736158425013316888719632763232862361579688166208001314119893527130984534897365302808394047929123180116599128274913929914653399712701644615252437819701977117470060531300318726862475314382727580989917866756252912152706 (-54604374352572334647/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_25 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1459997549281338210557806649354060912606137008375371431933108392831854533544753451347928726402604733803783418371992670727602655563249993201284203090024850673698781438332545516411714811749277597013908024785986048414896985962330121242656692475465989 (-2199158191297275040557/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_26 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 1314761657153439161219133370921637991169153485195306107031142107130539273683513760738578276262372396943774156843565222967993820972799217381501814331010676908247758162204019762237962352308921612666224136235431766978814762723451947328304297812926594 (-2206155560037238550613/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_27 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 623776862286349662329524487624856713195009438365404023582856113334027147967201342368681280865387167986420888744428059070504129838233663842717329060390881882704728235512650327836642827203868008699937420302983079067533579347797432894527690673971330 (-1091537494296090507813/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_28 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 357825294573172614076319488882600974854519637298589497498182195482994586486745824645379646870416978104477108635480298647525376897981618632781717045034406767400296080982497932489048001010184715994824275030300237393956638757376128870998321633681666 (-43605866340685011/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_29 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 115039268548555144469342578156351170522023697932888821796508790607323834288227174384881865770015930772752780893138688422726177806649942192855921449321986135685876322028436934390065861744975663406375035805918536868420076977713675779703898005962881 (-215776202957835215547/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_3_30 : ReplayLeaf 116 12 := (decodeReplayLeaf 16 820114046757084627159894547066591150623101398440774708757903768518877196066652032358748766231765566378893254227595242291835788505980714812904817379143009421165297098961016569930326030655448860610642174886816338863257720662377109715053735667253510 (-1103569470568582773627/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p17_3 : ChartTree 116 12 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_1))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_2)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_4)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_5))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_6)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_7))))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_9))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_10)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_11))))
    (.split 1 false
      (.split 2 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_12)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_13))
      (.split 2 false
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_14)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_15))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_16)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_17)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_18)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_19))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_20)))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_21)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_22))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_23))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_24)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_25)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_26)
              (.split 2 true
                (.split 1 false
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_27)
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_28))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_29)))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p17_3_30)))))

private theorem support_Hlawka330_advB2Span2Cap64p17_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p17_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_0.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_1.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_2.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p17_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_3.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p17_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_4.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_5_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_5.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_6_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_6.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_7_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_7.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_8_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_8.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_9_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_9.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_10_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_10.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_11_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_11.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_12_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_12.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_13_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_13.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_14_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_14.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p17_3_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_15_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_15.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p17_3_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_16_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_16.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p17_3_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_17_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_17.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p17_3_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_18_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_18.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_19_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_19.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_20_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_20.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p17_3_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_21_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_21.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_22_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_22.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_23_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_23.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_24_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_24.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_25_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_25.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_26_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_26.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_27_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_27.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p17_3_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_28_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_28.Valid model_Hlawka330_advB2Span2Cap64p17_3 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p17_3_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_29_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_29.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p17_3_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_3_30_valid : leaf_Hlawka330_advB2Span2Cap64p17_3_30.Valid model_Hlawka330_advB2Span2Cap64p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p17_3_30 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p17_3 : tree_Hlawka330_advB2Span2Cap64p17_3.Valid model_Hlawka330_advB2Span2Cap64p17_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_3_2_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_4_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_5_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_3_6_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_8_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_9_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_3_10_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_11_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_12_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_13_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_14_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_15_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_3_16_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_17_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_18_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_19_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_3_20_valid⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_21_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_22_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_3_23_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_3_24_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_25_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_26_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_3_27_valid,leaf_Hlawka330_advB2Span2Cap64p17_3_28_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_3_29_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p17_3_30_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p17_3.orders model_Hlawka330_advB2Span2Cap64p17_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p17_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p17_3.orders model_Hlawka330_advB2Span2Cap64p17_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p17_3.orders model_Hlawka330_advB2Span2Cap64p17_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p17_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_3_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_3_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_3_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_3_11_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p17_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p17_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p17_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p17_3.signs i (model_Hlawka330_advB2Span2Cap64p17_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p17_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p17_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p17_3 valid_Hlawka330_advB2Span2Cap64p17_3
private def model_Hlawka330_advB2Span2Cap64p17_4 : ChartReplay 128 19 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 329206310667321717664391387788265352717442586506072336559613408735084016054332630101793482061475509904508385475644947234765820914091960613237387079569658183402642053268278742083078958360351623774328852639354040742697009235177898342930937928808286307738256030559167039381571705693722256094710174045331858703525051767162930988291028269361475608884568763419177854577101917955776281678203070454297258623848181804195517727888905349113375669214127136623547847596310724948149671397851933675412112510 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p17_0_6,cap_Hlawka330_advB2Span2Cap64p17_0_0,cap_Hlawka330_advB2Span2Cap64p17_2_2,cap_Hlawka330_advB2Span2Cap64p17_0_2,cap_Hlawka330_advB2Span2Cap64p17_0_7,cap_Hlawka330_advB2Span2Cap64p17_0_3,cap_Hlawka330_advB2Span2Cap64p17_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p17_4_0 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 739862044645826176231231149498794118250450831672744486117836632165040556014299479210935174837365847976532824168340253245442738131861325060568615108190928185339527173542998650341245616850553470451189292176671567241098150384008316620782401808900352 (-10967544183958955601/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_4_1 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 456858697024167216527499925829587742848733606161330038207752653059977576542978907601224940682742656185840969280541074797170994690705342759178777595039094298389378190214355163633838041194069249082895326302113421265649751735974556714271754711228672 (-266787030319665446061/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_4_2 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 1590855222725163595559071118730050440096552361047391644593145394771342559179253577841323605421609137134527179241351539337802917429152500498247367268480395234563342250135836635054316212311588587422995979621760299922402080534248071778962892088242436 (-2179472058494500535667/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_4_3 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 706958284628946788524577336824180312766168540893426986332764485806063263928372558367935446536323203700107208436265364775482019628731703242759303881406869233097275864011099358394564027171387107697883390912440638933486210159554708816175999619703301 (-431800745014101853443/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p17_4_4 : ReplayLeaf 19 7 := (decodeReplayLeaf 16 665104147817152659785650158308184971294255878328693939060949065284894527454562012602271035556704608200524605450497802376624145169938793855853795032809653241626246805345872061461179339419830861850982297317975021300186766585742267192749199394443782 (-2205472450982296437603/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p17_4 : ChartTree 19 7 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_4_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p17_4_1))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p17_4_2))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p17_4_3)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p17_4_4))

private theorem support_Hlawka330_advB2Span2Cap64p17_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p17_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p17_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p17_4_0.Valid model_Hlawka330_advB2Span2Cap64p17_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p17_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p17_4_1.Valid model_Hlawka330_advB2Span2Cap64p17_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p17_4_2.Valid model_Hlawka330_advB2Span2Cap64p17_4 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p17_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p17_4_3.Valid model_Hlawka330_advB2Span2Cap64p17_4 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p17_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p17_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p17_4_4.Valid model_Hlawka330_advB2Span2Cap64p17_4 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p17_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p17_4_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p17_4 : tree_Hlawka330_advB2Span2Cap64p17_4.Valid model_Hlawka330_advB2Span2Cap64p17_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p17_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p17_4_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p17_4_2_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p17_4_3_valid,leaf_Hlawka330_advB2Span2Cap64p17_4_4_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p17_4.orders model_Hlawka330_advB2Span2Cap64p17_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p17_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p17_4.orders model_Hlawka330_advB2Span2Cap64p17_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p17_4.orders model_Hlawka330_advB2Span2Cap64p17_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p17_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_2_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p17_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p17_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p17_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p17_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p17_4.signs i (model_Hlawka330_advB2Span2Cap64p17_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p17_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p17_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p17_4 valid_Hlawka330_advB2Span2Cap64p17_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p17_4 p ha hb X h

#print axioms solution
