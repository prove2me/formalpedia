-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:27:30.197104+00:00
-- url     : https://prove2.me/submissions/b07c78ed-754f-4578-a6e4-521ba7b1f8b2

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
private def cap_Hlawka330_advB2Span2Cap64p7_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_0_valid : cap_Hlawka330_advB2Span2Cap64p7_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_1_valid : cap_Hlawka330_advB2Span2Cap64p7_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_2_valid : cap_Hlawka330_advB2Span2Cap64p7_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_3_valid : cap_Hlawka330_advB2Span2Cap64p7_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_4_valid : cap_Hlawka330_advB2Span2Cap64p7_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_5_valid : cap_Hlawka330_advB2Span2Cap64p7_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_6_valid : cap_Hlawka330_advB2Span2Cap64p7_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_7_valid : cap_Hlawka330_advB2Span2Cap64p7_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p7_0_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_0_8_valid : cap_Hlawka330_advB2Span2Cap64p7_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p7_0 : ChartReplay 128 90 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 55955045276449969355924006004466930029767526628751562001744660810616419869170304547968606848917680205281419616992970005691625598543131939775798137177060950956029554878497278251011112473204825288304740645029305209187424671954848626937154910253885393099055024502039576085126730217348905225672083777687410157168367345522063796815233205335271533369120848511920189192704391964115914247547281468911084091475154402624031757722747422295975235270692728169812550097098142018448281667794180268503041618259420965898167551564029359249196022573530443079191815865525369164920325814836649043512761639897559966243518104216152713429984726625640275028964848239882930874808491935402072733347667892203027794443584963506194602032379768757469449142213668868627162594301368956528329815802106378734863338207076675186168276134205579521029941401613348545405369445518119930477748586753997956814748707068293210172401410253596044162844231812014403753773970604407580237471167497776649126772138174221259872291615251864461589480984238569880999428286220808601545401773071467020531803534705244368107223376710272952235064812437147576890071364029311548646420577390184086900570755270393246209604359548295546144135184124501931493456958794763329389204283578349752337451163402278611504903688902103111911339055596984642945289922144669690072378550635963855520481946703806902771450085053146127738098600628884624748245609976285173778900848525044510988823654092205763097468043964689770044185493555170274472861321302679945670792345894206721063290397213913923448389096968751828271309956223329832786015927327953927880714084110764934773005987770965632370425248068824326705672281879361274692617213172052923111115970477698942704402674407146333844397661465260146198565427938854644297676439351740920783749791285122216485964798895176482485320251608939015098235866937537593813119151875534458434548107441208043401133377205090952393840942965905264993551996705224155379381599981036412302118506561857115413317488664149046301040280220094828753036948009211092196124192344972305381049363327174890838958356713494771786479347100721419424087692099510478992576866465235759871873865882581195664917012239602802967951565835207053404377614456076358699606045271250881538539264912491042904754893587678083595373957635801503241479290602049266949817962264413386666282273685829072087442945791472934124773011 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p7_0_0,cap_Hlawka330_advB2Span2Cap64p7_0_1,cap_Hlawka330_advB2Span2Cap64p7_0_2,cap_Hlawka330_advB2Span2Cap64p7_0_3,cap_Hlawka330_advB2Span2Cap64p7_0_4,cap_Hlawka330_advB2Span2Cap64p7_0_5,cap_Hlawka330_advB2Span2Cap64p7_0_6,cap_Hlawka330_advB2Span2Cap64p7_0_7,cap_Hlawka330_advB2Span2Cap64p7_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p7_0_0 : ReplayLeaf 90 9 := (decodeReplayLeaf 12 7960955932229987858609304811833301801854340832924643456994921998199184640616914706049266537676655796051348315898439614704311245069757879807739998316127032246467447262772233295275426048 (-2156120262301506534657/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_1 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1784165389112685077477037274123886464705725615587672174479084537583327339228188610637386181673776519768973963775682574178414233452750861583266555186853567605693424701050876795038097302101942826527958908879284248144151825741505712140364830024859905 (-5508758686503951693/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_2 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 2116599196570047603998896401783163758749622431480305648778521742362906497011618139753722607808761056971596743647596772594795993238351238184277328778470875276963590237192620807323791402242595025522804142980743314804554331968091359846909854036152450 (-108301365849114083379/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_3 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1796441516246793186731326996231231536182195007258566018201621406436382146730559326412649085081883133298503738840047550634427664567278541982221419135505214948922232819741903645793015596143183891599518976083785927377934458725204535097020451286089984 (-11018679182421606633/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_4 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1965481204069750391413082961417263598163741930969291499980309526448492249788593147220461876911529891321882219255914534248005258820421360960246267299941963738032358674877828666836052423813397125609444532354588769437197650705774889737867838589698304 (-54111326844298710531/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_5 : ReplayLeaf 90 9 := (decodeReplayLeaf 11 368456685064665606591824945499924879121258936970324994749535788730375954411209768596788536505220328207551838586587548805822230009576424615286461406655746131028635746561 (-1757658337334995977/400000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_6 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1140521803668502857267671622149853480243769364037420665076769399940907789064318973338806829960039991060512542179316296218239082045635647729018476403169216055883267087077283253660923187402432744056629631201770498346619437267345716689014978678030592 (-2142662701170514215741/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_7 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 598772094679295257030159649510561904603303077674464298064503528867482646315024554872218035052108467403517271711520283246592864363830891562240344375320576194226750751789611457870462378409227299651084670115590941740253722418226398696024363889000705 (-433503004339276772277/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_8 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1681908340293501074468868790564566160422462180976176189770282473229593960545683504940582542545927084150716071147416928156361274489215595236594063561292304846836568170170777643180113115793770963654978038009982901438973946788296730333264289319026944 (-551626524898478007/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_9 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 666401493375249619322942298454145751928689829395443818268126527010383669693210636894122451683042892639238812137116706075671059085049013434108888967300880920111575147042212108277080547339539195083360978744956264269624507643895895206751118554419457 (-2195778919453082334477/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_10 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1663944318707352293713063412309867274556771616646219789673813998719669450753291362300371264320678957928989038829576307769093472248252233943397359552885483008946775191665617565943646680783514655504525224488799610457613099432439630487276050928865537 (-110252393476258957971/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_11 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1878140998428614737973403553239682045334522411065887644137634513865990893368740963770152498053867778602993442462097685599534849929735567003204806427005338913650346550031195246626105251993662926076403303854297221478341014521382105341754073935454465 (-550881039159393811329/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_12 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 78399519023272717700983801620490820671210765920002241388484176113387603912246376503125188382999458887857179923670263198808913766185150437405313795066740996393261435557342711267380397540827278444257516637914026455733302416987784594579441214963842 (-218696229680639593119/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_13 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1132060822667256907837553306378373391609162908547038974179548210806994895231397798156521684553409886604760096166319008382010344465010996727405743548234940217275561652340026281603181831722146285651974712582912788421957251817413284008163887379497089 (-2142694646609637927639/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_14 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 640069035535042074417375231367052593892489385645505758209812147362768114199002852102013625478464848546267964359282514322198411603097449365811865947672383783422098106497078259940839121836353550893049659355621599555879024639264251882927661046464641 (-433285473571161708207/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_15 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1702324524187342088596497771767667768886983226621958985910743360876535250568251767407648314779586518121571034335592816350412085465999981821753294107377664100793409711541617505101049842321160858056356461336255154466643236858311438153892517008310533 (-220629367684593939/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_16 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 784445248692796101454427948722170345815103695085246066336595828942051077879783178342165032457293603717830306277650111233527280723434244426988673236491174354526652572917024636544330856101036078476906539016887318684171863269673603948739440480211207 (-2195579216521663145607/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_17 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1588143085995383912289640558231274768681528771790757393915933977434888114831096176073440567073693897413485273845328560630501772338952365760302468577329694949147078590027406502885577567551176796095586108140031059397222093529123782683854630318788737 (-2205071794734636252111/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_18 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 951325203106647176669644634251511102433205372112889777810968378217020265130927651540758145940756969951369323145299084658330562255876647813710202727717879337102715850273128547252156395491865575468118646520621173628600755903476266006997278396702981 (-275411682178721518527/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_19 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 101416020170485950647649687602610573933400702066033910719830483089792176082144141776993408210576601926731264633374987934262577480874897652223203528485000947380153606933228931022875524697438454507286153164801613180072969458712968771714460411154693 (-437388048449671462203/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_20 : ReplayLeaf 90 9 := (decodeReplayLeaf 13 37220915600964492337550401773807789667553930178314585493927655741438647854502330586374094767122661200767778019657163665079023982693236866507122733036439895829516888831610946852539993102261718730240129 (-1036140236251086987207/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_21 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 584106161591215815195835162472224315853549666215828018449307619926063705823564094460479383739448414573377069789336298485346074373869098724510985029730939760726688428446300849060528767392066531496772820231850465611371327825704115034451589621338373 (-1088715963147347741697/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_22 : ReplayLeaf 90 9 := (decodeReplayLeaf 16 1551458822264376325102057867452612313729433308170931806796453107457569761224320815875392484298982435940400155236030249541205460266119945407921805605206938075305505529006299858550424053176491970405012794291122208237863729620040148048283224880095362 (-542525100387253760499/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_0_23 : ReplayLeaf 90 9 := (decodeReplayLeaf 11 346163020917031043644769009718103168338465637371070798792876145965730008409857044740383236150017805134207610178750869954503852416320992014556058406040313718046914445573 (-2201883117380542043799/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p7_0 : ChartTree 90 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_0)
          (.split 2 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_1)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_2)))
        (.split 0 false
          (.split 2 true
            (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_3)
            (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_4))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_5)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_7))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_8)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_9)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_10))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_11))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_12)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_13)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_14))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_15)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_16)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_17))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_18))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_19))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_20)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_21))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_22)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_0_23))))

private theorem support_Hlawka330_advB2Span2Cap64p7_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p7_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_0.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_1.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p7_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_2.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p7_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_3.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p7_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_4.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p7_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_5.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_6.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_7.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_8.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_9.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_10.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_11.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_12.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p7_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_13.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_14.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_15.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_16.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_17.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_18.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_19.Valid model_Hlawka330_advB2Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p7_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_20_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_20.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_21_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_21.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_22_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_22.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_0_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_0_23_valid : leaf_Hlawka330_advB2Span2Cap64p7_0_23.Valid model_Hlawka330_advB2Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_0_23 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p7_0 : tree_Hlawka330_advB2Span2Cap64p7_0.Valid model_Hlawka330_advB2Span2Cap64p7_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p7_0_1_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_2_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_6_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_7_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_0_8_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_9_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_10_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_0_11_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_0_12_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_13_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_14_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_0_15_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_16_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_17_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_0_18_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_0_19_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_0_20_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_21_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_0_22_valid,leaf_Hlawka330_advB2Span2Cap64p7_0_23_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p7_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p7_0.orders model_Hlawka330_advB2Span2Cap64p7_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p7_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p7_0.orders model_Hlawka330_advB2Span2Cap64p7_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p7_0.orders model_Hlawka330_advB2Span2Cap64p7_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p7_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p7_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p7_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p7_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p7_0.signs i (model_Hlawka330_advB2Span2Cap64p7_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p7_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p7_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p7_0 valid_Hlawka330_advB2Span2Cap64p7_0
private def cap_Hlawka330_advB2Span2Cap64p7_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p7_1_3_valid : cap_Hlawka330_advB2Span2Cap64p7_1_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p7_1_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p7_1 : ChartReplay 128 116 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 482714591492468370555141134592743725542503139083272589157018799473948365554415634141801468256162156060505921317590644152960229854270540736367952230141535542871259888813735881532265080509499334891121832004076442596461752824221723373092588280898010454081497420545374147689142714049782159331041414861089542271747717416467201749176691161596079067988969243620981266239598500315760110387301336950753089921380519301268177912757874966283066531544324603887242347798415163915746408898495249465874630367127760961225870485205224188339858306805329571961715450301881303470925908724866695324070080469732853681602526334509758105083218370694646508005532052201322984084114282033058747375646123330579990966884973355770982136081380409535124075897433585583046804240805614678669527398688189920721442553733342111215589346336211129286663670202210089973389223727913787692516574348463841934569334477628269815961057499163560994872350552903498911989524739066716032722987610199757734716279952948298470489798579878438447267465825937743848899600750587087491818074206374931896744781985382658055049859650796708115995385883008538766833596410062452475703969887464118329024398817613201197255692700799554661147781729916194483498802031897671060785777002668779660759133386353701036657653777064333169641135497357197645177814720674249514862421339352295517747257429255714494991048307700060055356085174870582448589722769731166032431772208491016337297497664554147677299130702723738630697890517688262522751647348771250758192040742601981320573550300847997849371010916691275539304109698404826411215493250425682331434248754430723623840381280657570473811727762838420938598463196343984221993812877415656394886031274299813044725678631164664387632706624286682295667192986610776303575488818015384965508931008789534002005601154368978972655732660308258391858796709591126209019004739313926848302507775109202698284592894198186267539771153966889432149107091403372770756815441087436382625646587143457149754731545096271621179419260920872659120431811784274484359805135938022927608713702776461133998006325827985105305817202877025716512702529937492130846468122286174579016419277877524412194967841115388522485044924785638752621937441663882097918006502336682171416419750774833917803357344400780991524585568807576602344475029243281197577982521419698783414060844778114936928481584638923671788715940523708931165285839768275278678717441366333347475483082364900201603366527134598638036401749606501603238635353655009211142073391728817408447032538209081644745406236434540509201613941202747718855342937009410286831016848733714361047595042063682426351155963019542567234655153135685146830565093289957980584255105701331282008517962715726256082040507866001657876943386636824111057027146381369785636988894106153016558749729254875136706956184994092942470400654079274177051344084330039091927619755914856278509616540403947881558719346482126166340016474419850649968689246239390627569963444973738134342902599166901190284004393238826423519767248034817199833464159601501934803523013203983 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p7_0_0,cap_Hlawka330_advB2Span2Cap64p7_0_6,cap_Hlawka330_advB2Span2Cap64p7_0_4,cap_Hlawka330_advB2Span2Cap64p7_1_3,cap_Hlawka330_advB2Span2Cap64p7_0_1,cap_Hlawka330_advB2Span2Cap64p7_0_5,cap_Hlawka330_advB2Span2Cap64p7_0_7,cap_Hlawka330_advB2Span2Cap64p7_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p7_1_0 : ReplayLeaf 116 8 := (decodeReplayLeaf 11 1302553798175732905940447491480838830220129606415693122081748463080842662747208011874124193154295078892001459095820787934646159530340468224998646785689288248638261625088 (-10803298793968956729/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_1 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 464039940192927182430674558152884182317563808160267090726080775911429274074212732582246039263811885908975429035496984827514215134215637926469718837776206699984255106753617285029903323322247650481024385641119789692742738708011481384827380789874817 (-1068524275521903588927/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_2 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 375268091015507401651302977887762378349108314733856960847337017993169242105723806571534702066091538179486964152024965871874933154187439204641670507259301563767602796676733974524936061866888964928761722916729174997198807434372027268945628889923843 (-440639547196474710981/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_3 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1542502767238419777895175112668689133211040108295284829145301465150766907097598288956216767956405735466313633491202165870481392918180532188238676595837165881646413274143797720271049253764553082627092972955028277809243313453797248594316501594763394 (-441509996199346593819/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_4 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 2004621146444185818717142585067931663511262556204989143419433074184953280153983173421231912025813404179177284885554091937283881163755428303601013939955665320128920799287912360621111600771808751057316227785116794842776607723829457368206081135935617 (-2146133244133492389153/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_5 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 2943295197980157384348172055410584560801991997790507672583281943699103166521019236154295513186627583042524211468269943150556186172571248760254127429371792439860826118337127391501532594976021498503693154927183009545583159067613920507532480314118400 (-441321650130946569543/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_6 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1960476390393108995664240356377580053293179554664750730894320295242869449816573806137372330855550858929780634841132611799733182543954906045349127192085370068675805381002562593550656189016056834328482593100978353953917036205951048615435598537068800 (-1100698277688020616801/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_7 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 2544576508377664194111304555658160137187241106629198831500463992883723703737457942043593642885061347335399542061577415121996524706245107410832796296711242198254785006242124999538629431876491797432374079682487692066127270589642030690248755150442752 (-2191180504503068378343/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_8 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1341379901924730380653613507972235206280344695895549449941522269653289169904364314327749138559813150631549041677871977416175440007518012324560795799715590631044587104147514014886399516817347762907283544262376881126603973275062358650735708127035648 (-275608437482612685297/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_9 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 248965270508760513910867034443799042735903661919443516040068039400871720616562071134957837454878610292297281613912999900139118213755854741642875923076751505126970480289729724994739314149935733034624919446931855873666988494901347857250839539204226 (-1088785399561971844689/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_10 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1612855216328401287335227975450793185401581877350729152076585744906914662310575333369791785964514909419054435429288562747066493137717599943495067302678944118632729159538542566181114228764701460313772553481427026920423764652517595879341240608030980 (-2207618622692722139859/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_11 : ReplayLeaf 116 8 := (decodeReplayLeaf 11 1266990053558809469230983748587276761119552157451549172119771545263657762686601512922808448513439656678970027915395886932143420218438773203416253763155181198198238019844 (-220541813336446323717/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_12 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 2665392230226366886739653252136889493814311800863686854766818608713027924492838882074104069978505508813136062653731651419565249704461270971925090687645012936474073577691439942720472616554319755521313921531830788981555294632502733968459756726702341 (-220715629517462387883/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_13 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1954614815002636663683865375323306806939037130326831095193854036921000254449821561880743564450201875973910291421907480365338425934938222327154816790921840887998372914096120061905321027097457025302956430287309912277242862494620014257286804181537029 (-1100768690955095906949/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_14 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 2533169984094556697249990733652803097842279028471529658915512012202064760919762817093101593143045533425599459161226226633918062650311677652194013694759822362497033998171505779516924928622258023917050149792337962469052296834367547838907282996150533 (-68472871768875688461/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_15 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1305370722561189170344518457648223707217811712209300141888888101421634477439797498987895192991599092093164075370101843649368757268896918892696764549787993677566912149860046800527482584363290824705858355909733266154452984650290792999078041439174917 (-1102635819438879030567/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_16 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1425510135836650082803528294051603090146221391082464368876139984930834182129808211540204444893207739962303839441871096519102677789289129734275734285944589218575959711292979954109077864759459704878416720479704358502684323262801663873827112421773574 (-438589642956005488839/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_17 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1759014524267529064490416605011610237220040935202768795702269063179977838095728525813015263351295444787427533510694677075095948946083610552456602292303494792983263860155806722925256353492921166354422352788318234254952957452733089263173093213798663 (-551508904553285634819/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_18 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 611837079177131023522642154711565245827066050650371702833864180870189005591717197318924847297808441533568699961806960769648900961345044912851681403867859252525628443469855542806070606287253678638783152701527549896175407763081202080335794580721925 (-1102117861852380216471/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_19 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 700337701658106982135558039588513675429814698878957407514049772169886417858636104588573261009412295441669365676136093683595386402152265350677339941072258101906001720918616329748473540462463824560729632335227276632895320658703058908125167360999685 (-10981960523498517861/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_20 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 728151188016492285671860277224155324697185657426898386249421155695105238583046219008553431631184815586499354616955059221874936183556303060136569640440546722859339276652176852925622027194507815243182700969396211144571520601254327204163590471201029 (-549152390236988879679/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_21 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1732583062041152167606573562028620288345705045687003642928034331631924580461606614260598585463031198633594738566880918081268524841396862198139454042050728950192908421541597681827215424372735887993749196131630918379636543927153762479625270627598596 (-214447954369496425251/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_22 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 288954394939996506427748700123508013753623447177889628427954271968163671693660238370540447210452141130711557565132495371683004398980434478393387892205700693604426739635916469408988294908962762760420918930244693230766828262134927762577136083861765 (-2178109920249921879027/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_23 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 882267052083791466283981290046007317307653902230172323907038389378470928762885866388819970270673500251912476034188467275798776838316408393359061579100047520432735753266945668654251586379179836937158566985915926249365422392302953132678943439479044 (-1096237109586430983837/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_24 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1620837584965568627683918184790095290719981718944664432093429977486441243758870326370978035426434614913376850284410351089796507033464903725753587165086018388473697761040732098628941846076995072364418674981740283245640957549768067333901416344408324 (-2205512236157659986519/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_25 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 593407442645660998607517665732271176215744749662347127962802185589354973606745435716630208104568481249810782677046954030330871491142888350740677220589509518143704090947810790135144011915218022611743802394499972688244316407548150528816908412977412 (-1101971614374563613831/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_26 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 1217417424249268098129179060561536071883136976437401444804451376868523463151026460849321609668475658473158527510284887552159856714134674735092821162982858243904863763466232448352266909520193831595705256273175192713016564229133706482174767643033860 (-549082777178411137989/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_27 : ReplayLeaf 116 8 := (decodeReplayLeaf 16 757058176648007213173467820573142520806151384851957567101384780310922091975065346460633142653391057364578616292689879999212811499685089476041232260827098221093062686844365383539794022450887337068178929975842318085177538644033803156696246183252228 (-2196499623498529566399/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_1_28 : ReplayLeaf 116 8 := (decodeReplayLeaf 11 228887388760595072385994262285962957866755563752873972770951333911004500696444265182300683217600819321219238065364242579054525441714286241150178593413476097932188385541 (-1098762008344285142829/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p7_1 : ChartTree 116 8 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_4))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_6))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_7)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_8)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_9))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_10)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_11))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_12)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_13))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_14)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_15)))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_16)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_17))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_18))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_19)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_20)))))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_21)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_22))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_23)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_24))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_25))
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_26)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_27)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_1_28))))

private theorem support_Hlawka330_advB2Span2Cap64p7_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p7_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_0.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p7_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_1.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p7_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_2.Valid model_Hlawka330_advB2Span2Cap64p7_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p7_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_3.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p7_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_4.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p7_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_5.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_6.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_7.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_8.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_9.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p7_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_10.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_11_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_11.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_12_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_12.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_13_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_13.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_14_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_14.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_15_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_15.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_16_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_16.Valid model_Hlawka330_advB2Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_17_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_17.Valid model_Hlawka330_advB2Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_18_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_18.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_19_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_19.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_20_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_20.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_21_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_21.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p7_1_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_22_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_22.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p7_1_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_23_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_23.Valid model_Hlawka330_advB2Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_24_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_24.Valid model_Hlawka330_advB2Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_25_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_25.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_26_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_26.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p7_1_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_27_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_27.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p7_1_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_1_28_valid : leaf_Hlawka330_advB2Span2Cap64p7_1_28.Valid model_Hlawka330_advB2Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p7_1_28 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p7_1 : tree_Hlawka330_advB2Span2Cap64p7_1.Valid model_Hlawka330_advB2Span2Cap64p7_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_1_2_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_3_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_4_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_5_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_6_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_1_7_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_8_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p7_1_9_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_10_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_11_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_12_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_13_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_1_14_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_15_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_16_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_17_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_1_18_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_1_19_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_20_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_21_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_22_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_1_23_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_24_valid⟩,leaf_Hlawka330_advB2Span2Cap64p7_1_25_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_1_26_valid,leaf_Hlawka330_advB2Span2Cap64p7_1_27_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p7_1_28_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p7_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p7_1.orders model_Hlawka330_advB2Span2Cap64p7_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p7_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p7_1.orders model_Hlawka330_advB2Span2Cap64p7_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p7_1.orders model_Hlawka330_advB2Span2Cap64p7_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p7_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p7_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p7_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p7_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p7_1.signs i (model_Hlawka330_advB2Span2Cap64p7_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p7_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p7_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p7_1 valid_Hlawka330_advB2Span2Cap64p7_1
private def model_Hlawka330_advB2Span2Cap64p7_2 : ChartReplay 128 33 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 106199194965398780794783688645925405146067080508853113966137538190621185412928607162801788980940912543374765372490788540061008208356647054121568509762673351504179965954872830508093050276445927802614638194869818064941841461503756004497709277825757501149824114607590525169665246140705195751294644785548540719445945813810541245699040077553261004400336875269968442215859735113997149012416315248704354715305854698962480460395585074871687480430075889424431719590628925766688681077981672590903742998790467748331702503471239182424727324467116998401280707309386159488326446221625905015709370343172941545727406194149433630375972796364898527407288806418816675727913591829605653414173543458234133321219155297493639789285629272963071728511965894620624582123024864581945876457653196014236574053233806324048983398115062568189277615186249993962903717404556915078891393250 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p7_0_0,cap_Hlawka330_advB2Span2Cap64p7_0_1,cap_Hlawka330_advB2Span2Cap64p7_0_6,cap_Hlawka330_advB2Span2Cap64p7_0_3,cap_Hlawka330_advB2Span2Cap64p7_0_4,cap_Hlawka330_advB2Span2Cap64p7_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p7_2_0 : ReplayLeaf 33 6 := (decodeReplayLeaf 12 8619687033297008942042915554113332974628899672541170647983384860680039603571047112898478709861519558592987291033645438958243212386144187857038818703159638806361395108233042111292178688 (-542861104228957296453/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_1 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3509089714920467541059644362386785256005199317926802715375928337859117909025078018201196746696089952192453096003511251276182768294580657103692651391198235124781514235057442898628963620512873727687896490378258846545029479843629309890373823038423297 (-2192739046907262529509/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_2 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3325401284984140285759087940746404642384904161652081969763451740335064892399632969093909243574730369833562875733027650546235471053356914299213086809790160591422824336276840982729710914693675177726171365942195913053978389499732475659155081325379840 (-2162782630798821103317/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_3 : ReplayLeaf 33 6 := (decodeReplayLeaf 12 15248653011081967144625805134966483533750846175931618164679054128197820073296295875737056709438515397182113235334928255460361865203947850989125553182752716585882686783052976649012301953 (-2735278523887924617/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_4 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3045959829181551432487018409688264908560373729319284588711261693889382711733350138841865472136587825183610877633876197081733522034094961019385510669903590745152669301754695494777952118339833449714602912510183036696776534762651239955591260693528832 (-10981894803649959/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_5 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3044854579742370167074067722316519151264258299011413898804383095855247493054872271397106917742759735086456187578546738644996867660917271833078865902429268387870445193116623672998392725265893225754679518098939595913499199917180755614406031264727297 (-5230136804651255673/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_6 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2626076028267293270317265493223902981008620005668836643694949088204175959576790465018620166304674690399768441249921198112428572012973374505793785155119462072050501351596801223463723757120360039606042820339319408348850114367284053418577002357915905 (-109212350219253371433/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_7 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3046777989343078980993696399070127950486747226423981964622927843772089637289854614275321082002824644252520390139968476568666203472030335721323223197933850805505111819017052436015088412543275326941508938646721525308116612355196567546850293365276931 (-2196073391992751418873/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_8 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3055757174044100038065563310146659599525781040920859683877372716362672800925106539968702124678585141579396612446462410441539559132234860178092662857214553070918767031839691202682967027438917776733660482615478465084077018226981016464686276446113921 (-32705845885977052659/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_9 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2593093320001405965035791129537718753753800139141561616785252330437687686002411683522069989897874116527491829866844958134315438530954671753083541611312127850964484518379511566575752854021643386893355599525913033586540694060970054781417434725458049 (-1092096777331891069827/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p7_2_10 : ReplayLeaf 33 6 := (decodeReplayLeaf 15 433990483338601556591768565499490804885849803795956377060334026747370181171536002439662743275595634681043740171108873771905625949098889410154382624535604201866290449725869043706272747346192993891150380962365751978769912958058934402 (-2187319135498722150687/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p7_2 : ChartTree 33 6 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_4)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_6))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_7)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_9)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p7_2_10))

private theorem support_Hlawka330_advB2Span2Cap64p7_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p7_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_0.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_1.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_2.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_3.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_4.Valid model_Hlawka330_advB2Span2Cap64p7_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_5.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_6.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p7_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_7.Valid model_Hlawka330_advB2Span2Cap64p7_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p7_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_8.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p7_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_9.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p7_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p7_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p7_2_10.Valid model_Hlawka330_advB2Span2Cap64p7_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p7_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p7_2_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p7_2 : tree_Hlawka330_advB2Span2Cap64p7_2.Valid model_Hlawka330_advB2Span2Cap64p7_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p7_2_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_2_2_valid,leaf_Hlawka330_advB2Span2Cap64p7_2_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p7_2_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p7_2_5_valid,leaf_Hlawka330_advB2Span2Cap64p7_2_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p7_2_7_valid,⟨leaf_Hlawka330_advB2Span2Cap64p7_2_8_valid,leaf_Hlawka330_advB2Span2Cap64p7_2_9_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p7_2_10_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p7_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p7_2.orders model_Hlawka330_advB2Span2Cap64p7_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p7_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p7_2.orders model_Hlawka330_advB2Span2Cap64p7_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p7_2.orders model_Hlawka330_advB2Span2Cap64p7_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p7_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p7_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p7_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p7_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p7_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p7_2.signs i (model_Hlawka330_advB2Span2Cap64p7_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p7_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p7_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p7_2 valid_Hlawka330_advB2Span2Cap64p7_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p7_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p7_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p7_2 p ha hb X h

#print axioms solution
