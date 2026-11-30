-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:18.157409+00:00
-- url     : https://prove2.me/submissions/a2d008ee-ba6f-44ba-a62e-a301b673ce72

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
private def cap_Hlawka330_advB2Span2Cap64p16_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_0_valid : cap_Hlawka330_advB2Span2Cap64p16_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_1_valid : cap_Hlawka330_advB2Span2Cap64p16_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_2_valid : cap_Hlawka330_advB2Span2Cap64p16_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_3_valid : cap_Hlawka330_advB2Span2Cap64p16_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_4_valid : cap_Hlawka330_advB2Span2Cap64p16_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_5_valid : cap_Hlawka330_advB2Span2Cap64p16_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_0_6_valid : cap_Hlawka330_advB2Span2Cap64p16_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p16_0 : ChartReplay 128 70 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 753917992532135075822802330939308792349537791415787986295490179344832090184703613855702935340109604810920379601972590677051281974289561836558440412460461138410141746841680624163582603030430317722075360490416214002720343505869226908369765722140829307733147832710354448645885964626667764879855789456369680587333900021159124958408453297358030814479430864646305941062551404643691018177938812210525203411346448330347611227395983028192064237766569365781485361223888397912916015311226792319878041763931405276788538986588502341244844015478618150552447075919403158390095406311330205884046466797773806581869055373984785238264107267838981853616159386132082968927181770650498022268422910458221777712768334201866961715195833568780452250379510001395983823731030146782180490195703889280858749616930913613632805532634144956212031117278193847755134539579793744792067440410571781713295447923007768761366111385470045666916847218108845878041765558704255188787453311284029234753597765821265841305537265215163613358773811944025810612782648852224170271470298623775216759498540212078514794181438991843540999389727236300596956732074682271059778607471917356749159424722266191438981711811359425221081565654695429203622741625074041715663648613306320993055658960615820891052455455991164687674196450319690774477461105018366784893126778361999601893575748148392134194633057066322266082712003341193957275988196157246041314738672153518257606780286091132371094665825303769786402839581526254133514081505353232304096312765770401948390819053064888693763735167522366760749678866750775037154789536329898261405777527968226276435110901076387225208158441375689371270260850574329405912581355824947822237634670427671244860599485980684709877487381581080992791973601260559588294927792004536318388491644121079043989172996439180476664678403477759976150753043368 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p16_0_0,cap_Hlawka330_advB2Span2Cap64p16_0_1,cap_Hlawka330_advB2Span2Cap64p16_0_2,cap_Hlawka330_advB2Span2Cap64p16_0_3,cap_Hlawka330_advB2Span2Cap64p16_0_4,cap_Hlawka330_advB2Span2Cap64p16_0_5,cap_Hlawka330_advB2Span2Cap64p16_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_0_0 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 155494007925111847741995552652791764350590224196506905538525436065190227348335116161256007380891464830910819246708696196879280406332058560962577532610044242221817846866274970278002532459994265002964230904695123234352688278774784778397984419946752 (-1086550785989948467809/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_1 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1598642786362551396079862106312738323152835056338105376467518258715071882011940711504797825610088947243184333664220874588826513871624990100928206160685305830308396697371878550259903911575993155736271214447363046959573410283911610578344052423852289 (-439229159231269007133/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_2 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 2683726170331952684679624583650641094488349894432161963924266620309092345002295711242097147538240793673908534840093690674007911798858357178341113324369090382256155241316283601724635815046474808120913000174383621803221225184478816727891070405452033 (-543848263835361490971/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_3 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1145906173229190779908198130086844184584539074688064881505190556659462105639250294431343265365745623841174420791626671334976339550897168360308846560955314838797031920736001063686474300042118180081578489503578442644712501140984695445787895456530689 (-220755933841000509/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_4 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 2460034785043827956593177861386426745878909641269551003705741800042750565419202418243343146099861284265311352254482062656610999383682392893921807655292021726016505786401046438687905744652404718446256512552161360298426806786762466054225954433482882 (-87283003578591984507/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_5 : ReplayLeaf 70 7 := (decodeReplayLeaf 15 34526009849140704393394341206961873379905955456587631508813076585736241758354007305145518487868920064733313883425126030869088191617632131982404556329204713335593319216810800088460911566842691303724015787801638101910177076604256513 (-2206247644902125108919/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_6 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 371278716958655194719635662940688768381384567836171559926914324882507900612292615934898888161681994787340719458461494115991418153856898122174553956469165557464560226613874826373043569966128161462453862543241599331089393885825008104870906963406977 (-537625880676772927521/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_7 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1348344096014314567407219243874002988164873446076960166619601291880422458353909847976958699520517548314827109128067614832162620153945003975123934827228507928552021807548999030447005988374943409842155654878160703967203160652313151268405945099264260 (-1100752468319581703211/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_8 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1381849123395133717505018512841280873372751855517610504209032713022167177166110286781331346856430474710134677211855877461192541018339712880710661445413803365562609598106954137386685726281979832917278635787356902253716270313644844185992410128654596 (-6811714282473493257/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_9 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1118267956672051092893830173990094943906381760818521763953380745171569458019780357055800025279256170299083484642174742975787261974011840472455419215254558162371016357479208818958905059719280745554627211937606714849169928854269495033177893119443204 (-1095732498090029164743/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_10 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1079445682672706512414226971109813755490698128318981238491675276934046810864825624317281491880427037319642460612153793976691779955311406657051085205845579139923559777939222013063865321910886990218079058484510359435616028442483688888167713534263426 (-1103790300792134863071/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_11 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1204594077133830007938809957878856928828295203019079449501714383013615893582251578263788597572048120053888010057248912177496925888754606102876469023935365287816176356834751173795126830592154567735160023429462020592923432676730621262175032708882562 (-110082637807882210341/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_12 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 789946126177540097093513171667548430705936735036553199472835147568256167261429888270354442869195224394490312609544785760765346062721077671018716087693070422535815635057017954076576315297667921457141780717178430843481824482603696989426489134555266 (-2157508106048394353229/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_13 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 753062681562280548389415238196399280653219865796085154035165619707021657026049251163526027125004090344085436352341267115294157806613348502881386518570181904527131462519953137022097994027492727658613316230696164716675846111856905312457187416977538 (-219646369577148960627/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_0_14 : ReplayLeaf 70 7 := (decodeReplayLeaf 16 1064410091534503894307265439960269776432921589092431385350750609819350256597025417637955095731094647806053540376354664865989115766038276652118953739461193708719691542634232556974848328184351093364936153390217085551282649488538920776404495821381762 (-439670119311035419311/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_0 : ChartTree 70 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_0)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_1)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_2))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_3)))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_5)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_6)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_7)
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_8)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_9))))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_10)))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_11)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_12)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_13)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p16_0_14))

private def supportIndex_Hlawka330_advB2Span2Cap64p16_0 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB2Span2Cap64p16_0_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB2Span2Cap64p16_0.support (supportIndex_Hlawka330_advB2Span2Cap64p16_0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p16_0_through70 : ∀ j : Fin 6, ((model_Hlawka330_advB2Span2Cap64p16_0.support (supportIndex_Hlawka330_advB2Span2Cap64p16_0 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p16_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p16_0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p16_0_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p16_0 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p16_0_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_0.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_1.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p16_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_2.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p16_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_3.Valid model_Hlawka330_advB2Span2Cap64p16_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p16_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_4.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_5.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_6.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_7.Valid model_Hlawka330_advB2Span2Cap64p16_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p16_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_8.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p16_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_9.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p16_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_10.Valid model_Hlawka330_advB2Span2Cap64p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_11.Valid model_Hlawka330_advB2Span2Cap64p16_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_12.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p16_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_13.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p16_0_14.Valid model_Hlawka330_advB2Span2Cap64p16_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_0_14 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_0 : tree_Hlawka330_advB2Span2Cap64p16_0.Valid model_Hlawka330_advB2Span2Cap64p16_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_0_0_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_0_1_valid,leaf_Hlawka330_advB2Span2Cap64p16_0_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p16_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p16_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_0_6_valid,⟨leaf_Hlawka330_advB2Span2Cap64p16_0_7_valid,⟨leaf_Hlawka330_advB2Span2Cap64p16_0_8_valid,leaf_Hlawka330_advB2Span2Cap64p16_0_9_valid⟩⟩⟩,leaf_Hlawka330_advB2Span2Cap64p16_0_10_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_0_11_valid,⟨leaf_Hlawka330_advB2Span2Cap64p16_0_12_valid,leaf_Hlawka330_advB2Span2Cap64p16_0_13_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p16_0_14_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_0.orders model_Hlawka330_advB2Span2Cap64p16_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_0.orders model_Hlawka330_advB2Span2Cap64p16_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_0.orders model_Hlawka330_advB2Span2Cap64p16_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p16_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_0.signs i (model_Hlawka330_advB2Span2Cap64p16_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_0 valid_Hlawka330_advB2Span2Cap64p16_0
private def cap_Hlawka330_advB2Span2Cap64p16_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_1_2_valid : cap_Hlawka330_advB2Span2Cap64p16_1_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_1_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_1_4_valid : cap_Hlawka330_advB2Span2Cap64p16_1_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_1_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p16_1 : ChartReplay 128 38 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 130672264702979868074459330094078757412922114481078737518806859239320918866833594123731997468760994003775758723351789161590351968002355603631420259063506988111097281946050591408003920028509387832714310097991448447994284006347326285409566731273619779414742334545377518835824099715486964059758533530546278032867636856516323632854374915869386488029500818516283572799776973146152222352735988686959068019174954016862064743404697265014805037911376525355813900539079203734698145650455770039791564290258931919089339507381632130967822842158890494226337648683085249090760380074973102027646773305589979235076078366135780889380488480809023646951602671515111832256072146090754376273420252944069504137180099820989775954352786105023396652224805011024742066841741515858307893118974318237353940370586544702441868725380100513585092378003052285978036098496220929446437348269928823027806786901533131034994314824528000870566499975403636479927353514101562334885013948720643254217312776193889703336631195511 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p16_0_0,cap_Hlawka330_advB2Span2Cap64p16_0_1,cap_Hlawka330_advB2Span2Cap64p16_1_2,cap_Hlawka330_advB2Span2Cap64p16_0_2,cap_Hlawka330_advB2Span2Cap64p16_1_4,cap_Hlawka330_advB2Span2Cap64p16_0_4,cap_Hlawka330_advB2Span2Cap64p16_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_1_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 15 154590274188308120945879446732620935379561963027803593188075788017338244108084908683579024531287842346787536017261783177468838608248039200533640414510831442789373308959264649930730431574977033552092927312703358911978840004179165440 (-1087795186230761555703/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2702379680238620282570713231647487689570004094484726237497007558310131490370737251601380341539276425316866513291679748087014798097712736549599370538194140599003072518949772352928991479593326237535002043292665175002523026648032262573199205511561346 (-54564243867595011/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3468094762187122056660935462583280406948581956280135887260037061144982570185969729113248813968205178858622114689201434763859195487512622889201235764546847949330732875812899473625011441641598682241169073281052798292188645253100598793721437016965250 (-5400647155664139/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 15 103822269836515639829644989922908434223725843887976861970027453266922002840140763070921541207610717875689571317927383036788491794406530648387272422218472367799879981526835903507458019752301761571131973801450136303377211398109479169 (-2204018770234011116961/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2168326318533113662929725239456130873548593558675497728422423087673752282953522197730183737471918548766944492749927216305422155213697012414963094847976896068628052844606252412192234647389773413013119299789044875023076605698634805092996873114960002 (-5361792494673590757/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 2373574731260901989068110062102297866511590774327757982680393900232263604261558601891528535225314232910030605344008351687122170967855602933224594682301492040474620482040840076330939228607589070120275616392951055267450450641552604000255436506370178 (-435038740197643162863/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 490187881571250247691664813561636256586993451073650112761715705857789161888409825408057860602233931867134716562459664297552200516595151452446015047984821663578023347245067602559141468607371339508409050329424430322721147483918140079766004740071554 (-10884299159944401189/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_7 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 1341266259163126668441934793297358552250366918525644568303659801931329872226971096294737550458492805032833426262901658002384051594931785868572027112511522002136261110834003604154039573690726775672457431153615627821650561957054142945427558044393602 (-1102033777110947422731/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_1_8 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 844573678137319385428838814832452725587856009516470608740696618755859965859556381328155286637858132235516612427581853911327561391867021991463391031090270214906595769602838008474341817066353639408136757928986757505564375372383463725661985568456966 (-13575336616041485583/3125000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_1 : ChartTree 38 7 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_4)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_5)))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_6)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_7))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p16_1_8))

private theorem support_Hlawka330_advB2Span2Cap64p16_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_0.Valid model_Hlawka330_advB2Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_1.Valid model_Hlawka330_advB2Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_2.Valid model_Hlawka330_advB2Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_3.Valid model_Hlawka330_advB2Span2Cap64p16_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_4.Valid model_Hlawka330_advB2Span2Cap64p16_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_5.Valid model_Hlawka330_advB2Span2Cap64p16_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_6.Valid model_Hlawka330_advB2Span2Cap64p16_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p16_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_7.Valid model_Hlawka330_advB2Span2Cap64p16_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p16_1_8.Valid model_Hlawka330_advB2Span2Cap64p16_1 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_1 : tree_Hlawka330_advB2Span2Cap64p16_1.Valid model_Hlawka330_advB2Span2Cap64p16_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p16_1_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_1_2_valid,leaf_Hlawka330_advB2Span2Cap64p16_1_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_1_4_valid,leaf_Hlawka330_advB2Span2Cap64p16_1_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_1_6_valid,leaf_Hlawka330_advB2Span2Cap64p16_1_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p16_1_8_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_1.orders model_Hlawka330_advB2Span2Cap64p16_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_1.orders model_Hlawka330_advB2Span2Cap64p16_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_1.orders model_Hlawka330_advB2Span2Cap64p16_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_1_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p16_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_1.signs i (model_Hlawka330_advB2Span2Cap64p16_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_1 valid_Hlawka330_advB2Span2Cap64p16_1

private def model_Hlawka330_advB2Span2Cap64p16_2 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 174747988573940407380797801109286148346838811853414046798601983082880671052307 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 470050340852239812811217173796120435612487713092410129187131271218320951215588784671447284513334190404624454146137518411484272387657897011111054208115831747464869146624 (-137032393751659162707/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_2 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p16_2_0

private theorem support_Hlawka330_advB2Span2Cap64p16_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p16_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_2_0.Valid model_Hlawka330_advB2Span2Cap64p16_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p16_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_2 : tree_Hlawka330_advB2Span2Cap64p16_2.Valid model_Hlawka330_advB2Span2Cap64p16_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p16_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_2.orders model_Hlawka330_advB2Span2Cap64p16_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_2.orders model_Hlawka330_advB2Span2Cap64p16_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_2.orders model_Hlawka330_advB2Span2Cap64p16_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p16_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_2.signs i (model_Hlawka330_advB2Span2Cap64p16_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_2 valid_Hlawka330_advB2Span2Cap64p16_2

private def model_Hlawka330_advB2Span2Cap64p16_3 : ChartReplay 128 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 200149802295238847474730991767165560234292005952293177505583902501880709643158912486408112145309689178544153812924006176767245061406713302245574403494634817721220574984935455388040598061648563673788898121967 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_3_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 304047211186437311394159259486834563310823431990007706137175236484271956697753261064612614031547900722978688900040143847673681454385730639376450338374490427845970427968181080486359972872908488832358550992778724753061879388531093852819860894494720 (-2202343024844669479143/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_3 : ChartTree 8 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p16_3_0

private theorem support_Hlawka330_advB2Span2Cap64p16_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p16_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_3_0.Valid model_Hlawka330_advB2Span2Cap64p16_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p16_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_3 : tree_Hlawka330_advB2Span2Cap64p16_3.Valid model_Hlawka330_advB2Span2Cap64p16_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p16_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_3.orders model_Hlawka330_advB2Span2Cap64p16_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_3.orders model_Hlawka330_advB2Span2Cap64p16_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_3.orders model_Hlawka330_advB2Span2Cap64p16_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p16_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_3.signs i (model_Hlawka330_advB2Span2Cap64p16_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_3 valid_Hlawka330_advB2Span2Cap64p16_3

private def model_Hlawka330_advB2Span2Cap64p16_4 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 24069515887118965676391563348263353191139037064405581188832839932748851563576835054430200486685047798795 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_4_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1178563138571259163493765232872342567467262638465457480937130456133777609596480257251440496207134020551361859249622966362145595247289023676581496094674749456744351774266419014297133974533364076378739733195609807685304191087158315819234282627796992 (-134861897835373596957/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_4 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p16_4_0

private theorem support_Hlawka330_advB2Span2Cap64p16_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p16_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_4_0.Valid model_Hlawka330_advB2Span2Cap64p16_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p16_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_4 : tree_Hlawka330_advB2Span2Cap64p16_4.Valid model_Hlawka330_advB2Span2Cap64p16_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p16_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_4.orders model_Hlawka330_advB2Span2Cap64p16_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_4.orders model_Hlawka330_advB2Span2Cap64p16_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_4.orders model_Hlawka330_advB2Span2Cap64p16_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p16_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_4.signs i (model_Hlawka330_advB2Span2Cap64p16_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_4 valid_Hlawka330_advB2Span2Cap64p16_4

private def model_Hlawka330_advB2Span2Cap64p16_5 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2076006799161156247500011546277769663832592850910053429188326576566215958107172654788323065109207938982629112075148494058626076341904616138051539049754875959790921318706312344239654787393080099065239282314363876661333122479494400056929727721291776 (-1921069029831869477247/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_5 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p16_5_0

private theorem support_Hlawka330_advB2Span2Cap64p16_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p16_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_5_0.Valid model_Hlawka330_advB2Span2Cap64p16_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p16_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_5 : tree_Hlawka330_advB2Span2Cap64p16_5.Valid model_Hlawka330_advB2Span2Cap64p16_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p16_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_5.orders model_Hlawka330_advB2Span2Cap64p16_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_5.orders model_Hlawka330_advB2Span2Cap64p16_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_5.orders model_Hlawka330_advB2Span2Cap64p16_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p16_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_5.signs i (model_Hlawka330_advB2Span2Cap64p16_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_5 valid_Hlawka330_advB2Span2Cap64p16_5

private def model_Hlawka330_advB2Span2Cap64p16_6 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1769517376313393846817162338308370179564632740546442533915640548577793565444590439112336970409834055249518913584026163578276025847049574281727468759520375014272553384117706650556442006933710132340723835161005467740818160489906086952383303781466112 (-119113385302931433/31250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p16_6_0

private theorem support_Hlawka330_advB2Span2Cap64p16_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p16_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_6_0.Valid model_Hlawka330_advB2Span2Cap64p16_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p16_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_6 : tree_Hlawka330_advB2Span2Cap64p16_6.Valid model_Hlawka330_advB2Span2Cap64p16_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p16_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_6.orders model_Hlawka330_advB2Span2Cap64p16_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_6.orders model_Hlawka330_advB2Span2Cap64p16_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_6.orders model_Hlawka330_advB2Span2Cap64p16_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p16_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_6.signs i (model_Hlawka330_advB2Span2Cap64p16_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_6 valid_Hlawka330_advB2Span2Cap64p16_6
private def cap_Hlawka330_advB2Span2Cap64p16_7_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_7_8_valid : cap_Hlawka330_advB2Span2Cap64p16_7_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_7_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p16_7_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p16_7_9_valid : cap_Hlawka330_advB2Span2Cap64p16_7_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p16_7_9) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p16_7 : ChartReplay 128 148 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1770117521303785111811380413522470833119230024518229640832135469276843870965344925104685933236973075092336172780383472565457013438162311201560255638741192499796666425999099661313324801251123899550585974092131482563068458822881287175726034197217763389080441370103137290355245553309731695353765915351560113156292649996996382051636705257538509289872677666685294291264099828845353717513259627636814424686162615112018226552193635504116953194193569666628041804798622280316628652974028888643899085879877928409876361402539410032717369644166563538263206717338194309954215727207709496051603129990953855854242325101584520990923008940507851763227276323276762880343233108238794539019196963436405863193873767142001995810013588481104460358537532927656011233914757502749103321229107840333196464035880435277608660358617750528319913833188504019127716367371127125131792819816097550327889087199279988274599485373643170428829763256019330724819365334130861215742452186744702003293929583367101933402981565108791148677249877649366049587196772607226553918226615553771772480997199999143131442246283455828157514632293580421722521986168528172899992361342940082972581482316120975054847237757704100571371737559742001468104279137899005417743954796770278249266160759011555953842133048544062145394605799559392053109222104539336694197352984886808419479243817465401758159856674140794542002140074989131844853819117620375764791520215182617033594207262295079545902617495423618923935551408545012591156365450257154262141922865118726774534099571044820889822840119423691491544627261276543320231298086001489307339753454865695808478758277535939151480845665818581740506569696762430588590299989789380644644779087791651295381649235380068968259527088861375911221304822172884145202712519712732458659423045127070670362077771431239755515878538734154328406198453241501727278268163258596758759167159111823377184195090471940861837323540829653126006881822719296441392109653984419188669851415335558425229773164836049269576699544831646031713248714558059258417776482893887672407820683511662136533676015995470336435994499717340576780021276267200128067333148642593306307616327866032491934969715538806157909019938285171943080537422215271977024916017379702858888524164205782727492349854094269357259087992754128569985539751475249095693282745150316537600242390340089162135263363479173715392659101838766077186041096924652891261253475372278871852182499009214188670079909312816905242666045864758688921269376603244906445506887700798163579705692320282364616617809575095225766317790269920045652169056854608623741416981762489358995819420668917832713496488568475191114782934182650361577029901341236364287716872804384040869953488169269335776693430213523896290752788563439372335693153351002936585323235611059062428552034748003856556436091979105227352295425631384302415321402986638663516380465617023517518092552953602338555671519967502091960450971174292651636870213773685133856050008581524766992705023210200182236518411253845863813445490570871293371583092308206331649087389051351204343826365822889329145097866199999127372432173597300961074456256825587086690529340175795668055609426855645759138197627778281968481364902959793733661950248026625975817590068438503777779428935433591854475495202300196836677799995230716332095065436188477666763256827863251134729349803419675763560002159275143062698596946134006453936008040261750368917559161284158888104852107677202344423066998026937697985234014247696032803044531708028582297469745118999006858685436493646237296382793626925514850669493741381747752736865877700534170990521311099460417355998273483528158449661029414763321214017209122725211656868556992256933396735399579282006757507368629426693337751318521321416495824382219893825071245015747955744702720134710158457246440766056713402521202471058878016525203805125011884445472518013226066024918326487814352326480287088 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p16_0_0,cap_Hlawka330_advB2Span2Cap64p16_1_4,cap_Hlawka330_advB2Span2Cap64p16_0_2,cap_Hlawka330_advB2Span2Cap64p16_0_1,cap_Hlawka330_advB2Span2Cap64p16_0_4,cap_Hlawka330_advB2Span2Cap64p16_0_5,cap_Hlawka330_advB2Span2Cap64p16_0_3,cap_Hlawka330_advB2Span2Cap64p16_0_6,cap_Hlawka330_advB2Span2Cap64p16_7_8,cap_Hlawka330_advB2Span2Cap64p16_7_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p16_7_0 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 198947009572640849674682848352408980338581552076585245109998267059774593750568596703975550414297548925742377896190775331454035761032335942150509778066216784944973934798376200851195570059221295210011746521772402934370852578847422755055787505561856 (-2169378989707669710117/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_1 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 540198745178858875085692604763024490045272954684023863192626670541014675877415841549546096718422177736252906487030379520756758956056278287458392350437709103831263420453603063960540639916016664563027960902784978958598407226779189783395411102208129 (-2153677080650424162273/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_2 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 943740466923903347435201729196802961876909339349717415632355264011733098195373459065404186871170522416480153303471738552216968579461706139698102743276022540838497685984725884747979124724361886736458022555105384022821689423218770197537623916347651 (-1096888811123200296753/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_3 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 3266250266639593357830289634151609980976887522130194830356014754689605668366277476577443327693825338018537315741788318061781313686490423156764241643784667091139136514695827078205603745297393643250732394463819979502108511941904928826776946651222276 (-8617849577778597/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_4 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 1507984331898460510367483171466951609058149590453504830702357666885671546931848198317272481795307759923995531429545479070212573466534978073989410191356131157320468028975623553855003320787662009931424233179548240082862790829512420281126988545990916 (-2189456400715203357609/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_5 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 455407231773103339595494851406517426579857634767957155293986459723079287644253311954522029380233337879185298695271770284846709302492806137950605012540329783341533828415314003751953798579155832498694005126442081911059236547742573231788184374345989 (-2196020342736689607087/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_6 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 990661617484470516425476754919259338338743398601627552749295618094636543892499882120986691740478968137767693524878833291250890473348619074328550692083045836356624330126400856872816031370644775174389999072165379076520323034196874307132142298706182 (-1092869417961410737317/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_7 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 436452463058112585707978252211782681124667127441214646339414587396623715310882380743968904216836730831419892337281276474785270338053611062047902027767726611866898833305748113332876896182003196947161112927281215290668405753846199990222269457654021 (-1098427438012172263089/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_8 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 792628204748508746674417249852504104660548589972149162445401882782564550918869216719705232231013265794344733838392704251040998042703515124245633096494723576888477086521800547287470676410179284597414474822267417606808398779809692897044193964749062 (-275957801016536390799/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_9 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2181963241550156455106995109227345767115102795281780404660196921007676110487033436056404023115454730904217910989935529385011943027566698038665189634540806285948967831679253154339203297897979951766349935965259105628894476933602970601519936470163713 (-137446715094480410001/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_10 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 1890103520508926232766702266605710430781446889132250180406807686616335463336762334729570446440610311681758953316633474999923337705700652394347202776126631954107911377856793160354478508401936916628115979437194758935496008943471030459064710657011842 (-10929988414728514023/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_11 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 492653510142463918763464665166320542274917485615129292416525111793756813805189621867639095372260357787875334212476760292905603028305143095649092900855548115805181639460294471253675940561918166415376495351605148045289778494011608574348159822409985 (-550617290242586433879/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_12 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 839227545471895507152596291353995394118078999476309909259601660808032434221801088189083406394936644339841582039200955536253242778644430881150297401659267579009635325922609470761551778829518235492240148676486387204019298639076862160436114571235458 (-438401033676352497/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_13 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 1709955728095664677030587396699343832146841688384693562305977125439290826829734247427509310174699873155529114637482213287296823301304495032928326896761651749305291567746464570222828652530708435139026337759025253295169486674980251272588843722146055 (-21619969820949097521/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_14 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2214582543029451691613266433320543045965569826279134751269491982261442393136036405231505153994865676696295501581650446274560556372352785631333764677369452714386799816058652674224213603743916126152734381910194593126438403987643968343471938114195586 (-218072527743932859/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_15 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 387515931182139321399207746514609917787950835693001994169821486886730291734471120803058391035989086958958466536407159000931724240615047110551420732124154472402308611555867222414885686258368695076795375514052873605266907701944934517246715797733633 (-2194024080897502827/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_16 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 793706912364615637237016442996742810286913948328215937821527266709431590273763410798037487992079558470669735298451726273336063088265844788904333660388758541411612348718263666368374083635306286704134270992164399139512890268239004804093126219473159 (-21816844875133719/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_17 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2640108552078112275735307875046925890151015250076959882521828565065286837698547881708387359545980497282122601891243826945073918828058395303252315505336728503080423996404647851464388887843575134642014267898555262944297152406441312082229254383681792 (-550269166698109496883/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_18 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2059691235768085429485159624307159441214757106367607310054243111633016614802156487598467772179021719054297178532111199872635365792207862004961872980207603195952593354446302089565346178712655890041842379342469324508719453654568147007308968023982209 (-545669858961742678671/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_19 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2841752173690850423351511900043422334491750022362582732646647261062500067126980874122581837419855501589884014813720524123530331673197479983376306926941380763996065006410709345412165672483651436901935206377400154416753622944629279720735759605891331 (-136757132762315326953/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_20 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 810771064565502290045557585260137385376456472613150156668097714433023572758409254559584582347836294821891748583424994853657718464258267729153475703838477360087221763804376330417919847439303989786708700234655794852031961663253728357533697894777092 (-2195348324146537453467/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_21 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2301528632551899980089203540518154441037966365677648143737254378927254053420978143051478116433842462683913526048240114308578604623976709390123586566788080339269361922281198329087292038228690810032153652118272829397434487488653392505042968435826817 (-543871741604736447333/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_22 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2746602030098273126964701971767784771477766779247102829260075181276115157209673118199877958616685904186789173971791260789404056941335581440875259849659561587554208354230871282470914138178872542794156295064395366545549236888533365035286515414401283 (-13660277166455622321/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_23 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 769978001597271574559819434347120679494319096565655191986458540108634889364059980270605705406398239305734638527385642575668386675716864621586359911666525005254732374838861105187561625679314462101970710914076929773854188522903122019053128306761991 (-110139667779200625399/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_24 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 162443641780056043980262953135771146403747208174738484161024796785943956039024475847888220898917346155599106192512643110300439531512253774721782552721861235933915893728626300624289101849124279040508825632370974184445817175279035656847238373544197 (-54609158688494779437/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_25 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 530515017030983568452423292915802196640176689056427817084808127220022165359239016599267335511843184400785880146520627937301022766270512797974122964209456678576295784311641722892291866510284035685905477537141896260991327837819655596325998145233158 (-1103269797876298542867/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_26 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2527293353577747479550756771189235249783336579162519155031522667522870961522525030165274436576989488898974917975032164802565418795535586716344361539524602752773349397757886033204269855653119832218719735268151325092376111258226645041085209321603328 (-1090518351562006544157/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_27 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 1905346471267832736730893722005749201075711140715957498639722994637780975767664634690769908063880021286422041883917333754695809614152081875027427655829623767820099167242130205328580866878125630488062572804778939633825790440764823397549670733365377 (-1088432003828730600441/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_28 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2031291849735273241222808931054174436969774023303805415827447780880837346036895219661031020653032039051380451146425920479402945996511618517849773538462313108485901823703674573334227130658418780313286686694957204004281870291571169159177212161478915 (-137724256998696783579/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_29 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 622703546385038302249766727172464834900834039752489594968221718314215526226378635934514841136265567224862156939134156165609451919851754250877587540310972041683580196475305730477838815396052570665318073216114305232220740554570919142724325054951684 (-546888904586487532899/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_30 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 721399693168544766882527845301608890648561744349702585791734453460841620669657450561174398536535944640052911683445565285588529200443827059405247433145482646016769252991111680458398001814024457501077069094541741333846953888431447071067477575262468 (-3410821964448975951/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_31 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 1696612301901393721414468063709684141762542518787878130662183075090516165597642912490014269826253973934328601129230194753892543394132786565787517301892493219688917203841656552732360666473616889865040591607579330182567941010639081882629103982936320 (-109155515503530609/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_32 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 2125509591325296856266138783053057141652510300214374122394481798499867024821904116182358038713995405126570830314988256704697312844708543670132303333444889110329374425783526379170007674375125814248783798752454044315705996191236868664858667382006019 (-550473919897854647283/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_33 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 86232508508984543879424742973043012569707910375399682134622261780248866365602093799657616693743743481617545200384480036449543093356459403686799693904713267839203144193750132886512072351538874008732657731435646462761079361410593751074057359331457 (-215693047518474963411/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p16_7_34 : ReplayLeaf 148 10 := (decodeReplayLeaf 16 658451839683894315822152375910115057586609332371693294145813384697269024186562972331800890119857926746371534408880496361291472814861946268897605393282757222060844938819279497466952335648661358623181228208340679950580307003870755153415827642618119 (-1103662215086874949071/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p16_7 : ChartTree 148 10 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_0)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_1))
          (.split 0 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_2)
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_3)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_4))))
        (.split 2 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_5)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_6))
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_7)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_8))))
      (.split 0 true
        (.split 2 false
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_9)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_10))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_11)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_12)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_14))))
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_15)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_16))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_17)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_18))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_19)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_20)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_21)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_22))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_23))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_24)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_25))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_26)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_27))
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_28)
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_29)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_30))))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_31)
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_32)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_33)))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p16_7_34)))))

private def supportIndex_Hlawka330_advB2Span2Cap64p16_7 {n : ℕ} (start : ℕ) (h : start+n≤148)
    (j : Fin n) : Fin 148 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB2Span2Cap64p16_7_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB2Span2Cap64p16_7.support (supportIndex_Hlawka330_advB2Span2Cap64p16_7 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p16_7_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB2Span2Cap64p16_7.support (supportIndex_Hlawka330_advB2Span2Cap64p16_7 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p16_7_through148 : ∀ j : Fin 20, ((model_Hlawka330_advB2Span2Cap64p16_7.support (supportIndex_Hlawka330_advB2Span2Cap64p16_7 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB2Span2Cap64p16_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p16_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p16_7 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p16_7_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p16_7 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p16_7_through128 a
    rwa [hEq] at hValid
  by_cases ht148 : j.val<148
  · let a : Fin 20 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB2Span2Cap64p16_7 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB2Span2Cap64p16_7_through148 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_0.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_1_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_1.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_2_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_2.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_3_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_3.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_4_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_4.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_5_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_5.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_6_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_6.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_7_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_7.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_8_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_8.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_9_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_9.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_10_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_10.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_11_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_11.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_12_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_12.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_13_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_13.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_14_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_14.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_15_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_15.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_16_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_16.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_17_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_17.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_18_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_18.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_19_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_19.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_20_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_20.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_21_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_21.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_22_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_22.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_23_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_23.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_24_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_24.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_25_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_25.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_26_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_26.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_27_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_27.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_28_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_28.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p16_7_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_29_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_29.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_30_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_30.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_30 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_31_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_31.Valid model_Hlawka330_advB2Span2Cap64p16_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_31 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_32_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_32.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p16_7_32 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_33_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_33.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p16_7_33 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p16_7_34_valid : leaf_Hlawka330_advB2Span2Cap64p16_7_34.Valid model_Hlawka330_advB2Span2Cap64p16_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p16_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p16_7_34 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p16_7 : tree_Hlawka330_advB2Span2Cap64p16_7.Valid model_Hlawka330_advB2Span2Cap64p16_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_0_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_3_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_4_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_5_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_6_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_7_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_8_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_9_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_10_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_11_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_12_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_13_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_14_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_15_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_16_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_17_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_18_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_19_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_20_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_21_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_22_valid⟩,leaf_Hlawka330_advB2Span2Cap64p16_7_23_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_24_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_25_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_26_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_27_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_28_valid,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_29_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_30_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p16_7_31_valid,⟨leaf_Hlawka330_advB2Span2Cap64p16_7_32_valid,leaf_Hlawka330_advB2Span2Cap64p16_7_33_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p16_7_34_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p16_7.orders model_Hlawka330_advB2Span2Cap64p16_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p16_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p16_7.orders model_Hlawka330_advB2Span2Cap64p16_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p16_7.orders model_Hlawka330_advB2Span2Cap64p16_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p16_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_7_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p16_7_9_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p16_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p16_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p16_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p16_7.signs i (model_Hlawka330_advB2Span2Cap64p16_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p16_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p16_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p16_7 valid_Hlawka330_advB2Span2Cap64p16_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p16_7 p ha hb X h

#print axioms solution
