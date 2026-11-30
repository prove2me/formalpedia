-- Prove2me | solution 1 for Hlawka330.advB2Span2p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:23:01.318174+00:00
-- url     : https://prove2.me/submissions/d623bb02-eaa1-4af0-9eca-0773b31cba49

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
private def cap_adv330B2Span2p17_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_0_valid : cap_adv330B2Span2p17_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_1_valid : cap_adv330B2Span2p17_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_2_valid : cap_adv330B2Span2p17_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_3_valid : cap_adv330B2Span2p17_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_4_valid : cap_adv330B2Span2p17_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_5_valid : cap_adv330B2Span2p17_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_6_valid : cap_adv330B2Span2p17_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span2p17_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_adv330B2Span2p17_0_7_valid : cap_adv330B2Span2p17_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span2p17_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span2p17_0 : ChartReplay 128 76 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 192103437664985041970940222795997092256232793758061368643261026116404530350107584712866458348688979336442416153948270482246259956698848268018395302598049472572999583468495618922928298476500569367599036126598726752001545786418846771712302081796039040875400840166379297350214794232516924210988131725825435179827922300806681942026915624407189355210327029081181533676107682607257425907622384978403051685409672532798644557509413535822192069872907365396342274782444973916618300778645638701384458894720605245519322626132611062862842957511193535247396578471392963397144860753251456706502249047032927618505248013911582944611407637096574354520670243785755308038736049434526479463840561191585933269307136222126077625516764916946255800507972284738102608674766973108443772030271723835021995358968657757911836919890424130061160530688846830058493230749088849349208427995256515970690871510351530924858455279330765819497099637932168041504391563853388980083466987784992176550570548264112104588392119649886920100515565781760636059382242296697192001251034169284390005483839714848956764659119858268756589912046258253500820973515630629455278827492204800324556310052308280711452820164788629061837376379499154210698896093093260738239345111671287444106251104970982010053503524346674097898882057326590993675477327176063898156086819850260658055519960989050631417723451441903096628396315358879966839194252942105162801659295191103577778794745568722217145982809686962681337486554690408454539193793352231739845300443761744711016211588032378560636824422185670389611127110003485360586612717129229345065601101872489453067856808496574014901979354744993843522369183853254995714788290689497518254433628602093866918215712389729343554797050123592082417582622361877779092312115926396935733456136112313995794938604735517178081717108857110636572399601230870225226229356279776236105666112128796285105262861475271596188816191949467739230180475817724148051594032701615089825987179866282421281153062024322544306263 j.val
  caps := ![cap_adv330B2Span2p17_0_0,cap_adv330B2Span2p17_0_1,cap_adv330B2Span2p17_0_2,cap_adv330B2Span2p17_0_3,cap_adv330B2Span2p17_0_4,cap_adv330B2Span2p17_0_5,cap_adv330B2Span2p17_0_6,cap_adv330B2Span2p17_0_7]
  extra := asRow 0 0

private def leaf_adv330B2Span2p17_0_0 : ReplayLeaf 76 8 := (decodeReplayLeaf 12 5971306905393667778190348337606773039167872384484490553940164167579973256535429313206134757629012614012354637200730827496183521599680392890790396916514239875688846293783027230898061568 (-270788051862952952397/62500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_1 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 860533857198663092537188077486338319411455515589385663096196408701058528963685830587918458408646938842725745459618278998729546942918034302018596313571777891227001786876794826688556206575770653126934660120772214553831959076784633902883951071346944 (-266688639763649767443/62500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_2 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 2875524963526239867252841634489437534812201075376260703069165701461327168319205212686866456359765283573639967106177889836460233696331466403967156426193660996185460176436676915804134052928245064324752629715998622303103557463703358746351356454830338 (-10966684852794024021/2500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_3 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 1042768816270209800366752388447076805590077969052418362674361152236345207196079512844352129879124270101520263632153433652505222734182544892679081229766113513558358827158921570614270290472798916054261192292967481742364137588373337273918738465751298 (-2166607190860995047529/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_4 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3123068930411893155371958237400789249861910939590186936778710824026098619905721257075572811478170864738939363746806812624238766918986038947842256951193939959502408820336497740999930500688278064267841015438026480402831616312770855695820461734035712 (-171789635775904053/39062500000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_5 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3373272862023775670086311085097437104251770806839039776872074935077609922002242783005312791297792366322614146524773164655653613751252330783146306562277101110698017649522252457235113890251144938947549085249551206685593739352010194205764617789907073 (-219120007150470369/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_6 : ReplayLeaf 76 8 := (decodeReplayLeaf 13 28629266692667019200548984784859331126718172772160411627513983525065101610017832108027028367659031353173388822703980818995064868065788297287791540938949859242767256355754524654827646326503124369867010 (-1103768955394738243119/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_7 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 505587400434672490765990264842410323583169645131918206199732571372236781761619451294336756044371595345650724021913769557214661891466142076349900206078807182128055272512398679063695468850957251294279046088728865978109851916004595468777861448139010 (-2197086220882881801837/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_8 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 1122552286179833327866583670138440394883235626144268105039817396272529229921224729706055971370399263597473312783356093538722383962034540858027532460656909870794103103198250191187805423680875655686996620589285362140344877137464993220278010201747714 (-2205061123776840568377/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_9 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 2536056635264571970742225130502685840138245298533346677733344588314427765176710494862195391095865030133921581851413103767475365273395183669504489102155062081729646451431101531037656262588577636413569774157309181471152414342964343089363245598179586 (-44118932234151811491/10000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_10 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 747461210828553493990157411703308805425638578028404054751101092755403071346783023430425858687397733096133441512136187216720886685259676005787952139723306684947524893301686460147747760978848137775697658680118373390545845241610246864821861967392899 (-2058023172799057324959/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_11 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 1521649906540020022639012806100027873404589798118200827758454032279637556977208247750791131592649685329960367428055750203767623091453728229252281456814608387362260809299776608865012359371204046412155043304239204377501155496979675874322765375213697 (-2135832626749347579609/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_12 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 579419198618185124154429206071589405913608505550537095032043239129697699051812203008380875036115583156444862686664581054140797497857036151695918713364715599149255074956561530454750061110144558164015508640894237760233674182117188301304289259413633 (-67877000046800996571/15625000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_13 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 3174139096671731744936105714817447784127437590600643507182138890354552770866075522842160570273439044004724208784541117203458901441451194442334284584947361948432926870833759734981037176854824584156125813104063514253887377308868526888134571707531524 (-109246718592549521973/25000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_14 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 349207172434920562313069826820544975824771643408191579420123333877665857818176797174434720995298167246755842946986262340762737161716275795843828514565471343601846889664648035262476636294574122227701780385013918402905420501849422818497793861153029 (-1098723789943654806951/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_15 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 1304198245992119730781160037996037036683371173058869154818374448657719081582128904380627615125135085747236032675705871832553631471521374337880667591183408647768303274703868846912825926434237909455953091490529721423065966294020590339814693283295494 (-137813986621410356463/31250000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_16 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 2296913194452435459553452773967621446376627070244479737663699018735617127381733107625830037493416867476447513407645249238626009180865838386132742022994386483447154112519000881889278298066182353786475150937482582181829833626440334297243850284400900 (-220188280733803116969/50000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_17 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 374180657677390020398015620277755968821031364080840693989263547140602595117974713263517019013915666104885817349375191121766805963347866535151256311329082789767592876912246327586645401060156360107729523115036242388454024346133880887196273239974148 (-5144058728723323509/1250000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_18 : ReplayLeaf 76 8 := (decodeReplayLeaf 13 2611358017201577916868659273844160726474570635302940239202436471931406365627346120189934984594667035245483877740975664041114923846041695320781083266250051591064091785972704740416838597468269268021377 (-518928629173975721691/125000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_19 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 1080138583141235679783014596609564430763309433324250216821847458987801974528252811798002839177217455621101258209948861317942249879626135685683553106123124824614061130391641150944911559026987542069608631966350901048555351569313323961529682116411652 (-2172244148131776621801/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_20 : ReplayLeaf 76 8 := (decodeReplayLeaf 16 1469775358945352482304687876576121518975653869636416274616312818807463767503087400316716151105724458548098857051279765973952809861899298171088141382044722214692626947777125315225705088533662398303439641906919732024647722973544735520987739665780865 (-2163896119448149420377/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_0_21 : ReplayLeaf 76 8 := (decodeReplayLeaf 11 672283503416010028494241284666907218663116555404529575547835341822084454227718550189759000636808556700603274099375351555637825198151825628131857340062715698704192831748 (-110060153820930192627/25000000000000000000:ℚ) true)

private def tree_adv330B2Span2p17_0 : ChartTree 76 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_0_0)
          (.leaf leaf_adv330B2Span2p17_0_1))
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_0_2)
          (.leaf leaf_adv330B2Span2p17_0_3)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_0_4)
          (.leaf leaf_adv330B2Span2p17_0_5))
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_0_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv330B2Span2p17_0_7)
                (.leaf leaf_adv330B2Span2p17_0_8))
              (.leaf leaf_adv330B2Span2p17_0_9))
            (.leaf leaf_adv330B2Span2p17_0_10)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B2Span2p17_0_11)
          (.leaf leaf_adv330B2Span2p17_0_12))
        (.split 1 false
          (.leaf leaf_adv330B2Span2p17_0_13)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv330B2Span2p17_0_14)
                (.leaf leaf_adv330B2Span2p17_0_15))
              (.leaf leaf_adv330B2Span2p17_0_16))
            (.leaf leaf_adv330B2Span2p17_0_17))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B2Span2p17_0_18)
          (.leaf leaf_adv330B2Span2p17_0_19))
        (.split 0 false
          (.leaf leaf_adv330B2Span2p17_0_20)
          (.leaf leaf_adv330B2Span2p17_0_21))))

private theorem support_adv330B2Span2p17_0 : ∀ j, ((model_adv330B2Span2p17_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p17_0_0_valid : leaf_adv330B2Span2p17_0_0.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv330B2Span2p17_0_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_1_valid : leaf_adv330B2Span2p17_0_1.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B2Span2p17_0_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_2_valid : leaf_adv330B2Span2p17_0_2.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv330B2Span2p17_0_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_3_valid : leaf_adv330B2Span2p17_0_3.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv330B2Span2p17_0_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_4_valid : leaf_adv330B2Span2p17_0_4.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B2Span2p17_0_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_5_valid : leaf_adv330B2Span2p17_0_5.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv330B2Span2p17_0_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_6_valid : leaf_adv330B2Span2p17_0_6.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv330B2Span2p17_0_6 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_7_valid : leaf_adv330B2Span2p17_0_7.Valid model_adv330B2Span2p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B2Span2p17_0_7 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_8_valid : leaf_adv330B2Span2p17_0_8.Valid model_adv330B2Span2p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p17_0_8 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_9_valid : leaf_adv330B2Span2p17_0_9.Valid model_adv330B2Span2p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p17_0_9 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_10_valid : leaf_adv330B2Span2p17_0_10.Valid model_adv330B2Span2p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B2Span2p17_0_10 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_11_valid : leaf_adv330B2Span2p17_0_11.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B2Span2p17_0_11 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_12_valid : leaf_adv330B2Span2p17_0_12.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B2Span2p17_0_12 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_13_valid : leaf_adv330B2Span2p17_0_13.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B2Span2p17_0_13 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_14_valid : leaf_adv330B2Span2p17_0_14.Valid model_adv330B2Span2p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv330B2Span2p17_0_14 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_15_valid : leaf_adv330B2Span2p17_0_15.Valid model_adv330B2Span2p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B2Span2p17_0_15 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_16_valid : leaf_adv330B2Span2p17_0_16.Valid model_adv330B2Span2p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p17_0_16 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_17_valid : leaf_adv330B2Span2p17_0_17.Valid model_adv330B2Span2p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B2Span2p17_0_17 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_18_valid : leaf_adv330B2Span2p17_0_18.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B2Span2p17_0_18 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_19_valid : leaf_adv330B2Span2p17_0_19.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_adv330B2Span2p17_0_19 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_20_valid : leaf_adv330B2Span2p17_0_20.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B2Span2p17_0_20 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_0_21_valid : leaf_adv330B2Span2p17_0_21.Valid model_adv330B2Span2p17_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv330B2Span2p17_0_21 (by decide +kernel)

private theorem valid_adv330B2Span2p17_0 : tree_adv330B2Span2p17_0.Valid model_adv330B2Span2p17_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B2Span2p17_0_0_valid,leaf_adv330B2Span2p17_0_1_valid⟩,⟨leaf_adv330B2Span2p17_0_2_valid,leaf_adv330B2Span2p17_0_3_valid⟩⟩,⟨⟨leaf_adv330B2Span2p17_0_4_valid,leaf_adv330B2Span2p17_0_5_valid⟩,⟨leaf_adv330B2Span2p17_0_6_valid,⟨⟨⟨leaf_adv330B2Span2p17_0_7_valid,leaf_adv330B2Span2p17_0_8_valid⟩,leaf_adv330B2Span2p17_0_9_valid⟩,leaf_adv330B2Span2p17_0_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B2Span2p17_0_11_valid,leaf_adv330B2Span2p17_0_12_valid⟩,⟨leaf_adv330B2Span2p17_0_13_valid,⟨⟨⟨leaf_adv330B2Span2p17_0_14_valid,leaf_adv330B2Span2p17_0_15_valid⟩,leaf_adv330B2Span2p17_0_16_valid⟩,leaf_adv330B2Span2p17_0_17_valid⟩⟩⟩,⟨⟨leaf_adv330B2Span2p17_0_18_valid,leaf_adv330B2Span2p17_0_19_valid⟩,⟨leaf_adv330B2Span2p17_0_20_valid,leaf_adv330B2Span2p17_0_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B2Span2p17_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p17_0.orders model_adv330B2Span2p17_0.signs := by
    simpa only [model_adv330B2Span2p17_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p17_0.orders model_adv330B2Span2p17_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p17_0.orders model_adv330B2Span2p17_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p17_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p17_0_0_valid
    · exact cap_adv330B2Span2p17_0_1_valid
    · exact cap_adv330B2Span2p17_0_2_valid
    · exact cap_adv330B2Span2p17_0_3_valid
    · exact cap_adv330B2Span2p17_0_4_valid
    · exact cap_adv330B2Span2p17_0_5_valid
    · exact cap_adv330B2Span2p17_0_6_valid
    · exact cap_adv330B2Span2p17_0_7_valid
  have hExtra : model_adv330B2Span2p17_0.extra.eval (chartPoint p X)≤model_adv330B2Span2p17_0.extra.bound := by
    simp only [model_adv330B2Span2p17_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p17_0.signs i (model_adv330B2Span2p17_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p17_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p17_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p17_0 valid_adv330B2Span2p17_0
private def model_adv330B2Span2p17_1 : ChartReplay 128 89 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 664528622239292920981114237439847609777578829275112176735606325743582196191110644159312733774773249440788927736621093064847488398587098154579999971866968935946856785225971875781372816000256872367745986055134763004148123803303331042397804208631269889496318006695515911900346708172178267160873140894137993421122584451399867708510890503522013892656073370925546186478897762777221730686866028556707450889077783730549049637352801162989957883745630876110832742797280668484170302844942601983301429240218164581111665342918218107147950306643980506007777948484258865387369223667781390435369722835628586276818129976482342302226195090231744903433630072481984877545572376990834949130977330882879677603893053301382030508697875580887692624258070521393165296804427140681742281063849277773303677589843216444501485048673262010600268417268610495122396889437869347252239924489827103638348953082295038837429352626310714087568392834018595972141304178398939458098628514415168095899335510676413391876237461770478709544047383526655542315581026591163493932253861977728052884212660627487432455937350138430890067267031236004454597053194631694060993819844423355654205493175220672792244689480024320250437260232199533227876095898381719514426915225816337131621260858649135202818897178630904845752205033583443062326986720976051646816750880416785803526761678863980477852586658955257945420104984145414998082538393568738006963165947969755671335210802151272042225512223784776620126660109860922002768895095079334188135433872675904008435913138962194167568035149539343943692498934983910143427543811293013741231473041140800993027523584593973571324669866057161795946447636551816427888035349100009755324855140574975411730540742268356623686055893246878550316165716430661966293553858477990505425545555959683155973062840775922871057349528670495865474669767303785696020542622626522300638824939420694578458404929649380928151093566397185685560502417652206339889353855110153916667369427435099972128614600550271607782544517324984101675285571034713348421014242487107734187114774843366540885011881743950266712193442217664406287812629347769806380783675279316572423564642814598759251887470358009457069351801842949974783024129896369688703273118147592663808831103494213054031509898694753489068011153159997767747868907582106815993102045361812070341644050628855507 j.val
  caps := ![cap_adv330B2Span2p17_0_0,cap_adv330B2Span2p17_0_3,cap_adv330B2Span2p17_0_1,cap_adv330B2Span2p17_0_2,cap_adv330B2Span2p17_0_4,cap_adv330B2Span2p17_0_5,cap_adv330B2Span2p17_0_6,cap_adv330B2Span2p17_0_7]
  extra := asRow 0 0

private def leaf_adv330B2Span2p17_1_0 : ReplayLeaf 89 8 := (decodeReplayLeaf 12 5528578426957831417108929022188585064323492646494555255941279849830032728367401317363713910601674479415027554910030809639010159751723812706664378178153327744355469088477583154267750656 (-10812066033783366291/2500000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_1 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1050111211803409305705213502877325897287640081556818802578908827104247935305066286631911112637666867354137550005903988754060337374059091637716083110829969253811159212231268958044117285371974652327382336715607490908767180568273885464760139201274112 (-213321856390068831/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_2 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1586958810166400513331492325441570725991108273802344162777040148670906652078766735017288865490822242006275130962958884022555747963351834868026789684297729192738368370565751410878090288811314595015794395722365319591975858095097319207984903942033538 (-551822969957767986687/125000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_3 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 713690895451645484022484516006193628405693870151960030227285208028629373797961035603161179543098054927136813465776727371408953375455156024033647867249915496397838194838306316602674267835371787445579151901716975410219468042756220435404471223648515 (-67773823470461281497/15625000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_4 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1602264013091301439838451553573562933366555453798605402254023168803077511110968438778314232862009298862038396200648077646670116746897460012848977697719472587144409435787792118921661557224821590983127123937608880874826387675736890725914520919146752 (-1103244281801720896161/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_5 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2361900027772321318983272640367629426698026007212569999284406909809671279157236852996230702254884538230759240617427270249676747531003842168157467326644058618615539022812472432624685668780223985013899140714469411327125023629567217443748875140006144 (-219246754362953253/50000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_6 : ReplayLeaf 89 8 := (decodeReplayLeaf 11 438202488043485968080804770191407675264375000797871588421364538677766237839192086758915037979639945150191723084468859107696897376687624985711004087616676901609000075523 (-440862627211911716703/100000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_7 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1015827407221306070072134041575951164314808010536839632571302209966768048501916865167248531691579888201298701128082058263333553937711746195228671686090021992214096858559677969453523707152167354543112035609062608398836077355732654603245138569093379 (-2195742630577707185163/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_8 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2091940748962601005233420104538982549870246888359547623138463746170625932620292038224293106186964134873895728773758002862656982039332357897443508893754882925506979874662325214429501794453236609719464917589663240844050052556612648668651392180470019 (-2198675415268117217061/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_9 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2055713530736490063556646415374378439947101696315122285287484243783417750015567957919789836329633204403273030842431424808662726996659776938369134686286795023270446015271267075249759445955246468470405473516440871554886707665395310750884289744564483 (-1101625044071140579677/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_10 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 111911110230800160278110892740108527416600326044732703357300962378846380144438400931868128773985314325588276789763584052904433631239604724766704990661135761470846480920151748684095574334380184164022845939506172144285110532598793495908509513408642 (-21813448958886932769/5000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_11 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 762813480558455170324439752814067741987719856529587175027741257187903361540829763987716105189396353313862753439902277021802492028529694155943537263871379614313430863485235650579860723343872978785012276546435847304203945683238111004588642289049729 (-1068535981749906946053/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_12 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 505424685254350867174409624780694069410863406221544101779268051267205350011564173481838135696179148313799870280181924296064625630040974786341098978252113788035303933582163500845555427597138681787178031808768291106326345662874070926909356566405249 (-1355702730008674143/312500000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_13 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2057087506366702779317148674805912545347780815566567779264622914541602588936629744040346069830244963837788354799885896831460475372675023167564721092020639745260635104494823554091281046557456493726870440712793508219774680648039172778138987029528836 (-2186544469938252902307/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_14 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 665858935794637139614107968276012437674040524789407375903403331154573251010560452664101107468103108306604560589642082093833469701430380954081702331417856160742799150462603890380623866270486429907444676336674804319345995374015701745515731316306181 (-1097961329077875394113/250000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_15 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2098033490869056702807636522371615651869765033494196889165870273379571684577826069530943836364916228703721092059677636214284686383398886828300745225627302751995378501175961439984820990563895097660452799643240611268025227737939528209357453135380742 (-2198700054197065594449/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_16 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 2202419277249006094595608018023820792572444287147204969428365777768708510743390482051462620974325425183686517784342023692857809085005635969092132419332694434161238907121983790453859478237223185411429507486241753962451203022311730143649255811551492 (-22027054039765113/5000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_17 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 113067593984002747024404662113415685662775490475805939198049630784628327764007138236920689479295661477800984733153606632234422872691753252601962409691172454876257862395773801758760423515005546894838619674442998794476014524822304757521607220670724 (-2182806629291149324329/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_18 : ReplayLeaf 89 8 := (decodeReplayLeaf 13 34730883791116752118147550885546440264755120580718631423063511043256427218260387109485697828052635017260116677079090776851182033286909637976548046082281789810651673812603510756878175808295501516509313 (-519117570391893753813/125000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_19 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1817662732648747824496392038842815265097349447218295751681122124507960084761312518711657051465452357972139644936914450472720156337579890693973931120161782068700299784021230682080670301989827138145117845882695658238814677277749245302415421322141825 (-2165161792935041790321/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_20 : ReplayLeaf 89 8 := (decodeReplayLeaf 16 1397215562655705219761554375098916820663909650892542333382021812836560091969534223410149744148478715752777971004110517683279373077816149368381595909025805904275611464289426472721981631879450158675935514244520071255748981957145229801198855143227652 (-2165530100937884568063/500000000000000000000:ℚ) true)
private def leaf_adv330B2Span2p17_1_21 : ReplayLeaf 89 8 := (decodeReplayLeaf 11 1164958259790339440439779000669500593652254952000348682532412172386467216727291270018059895613903421353997949663599851005627119405702510583578678128650136200626679775492 (-137820625565454039561/31250000000000000000:ℚ) true)

private def tree_adv330B2Span2p17_1 : ChartTree 89 8 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_1_0)
          (.leaf leaf_adv330B2Span2p17_1_1))
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_1_2)
          (.leaf leaf_adv330B2Span2p17_1_3)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_1_4)
          (.leaf leaf_adv330B2Span2p17_1_5))
        (.split 1 true
          (.leaf leaf_adv330B2Span2p17_1_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv330B2Span2p17_1_7)
                (.leaf leaf_adv330B2Span2p17_1_8))
              (.leaf leaf_adv330B2Span2p17_1_9))
            (.leaf leaf_adv330B2Span2p17_1_10)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B2Span2p17_1_11)
          (.leaf leaf_adv330B2Span2p17_1_12))
        (.split 1 false
          (.leaf leaf_adv330B2Span2p17_1_13)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv330B2Span2p17_1_14)
                (.leaf leaf_adv330B2Span2p17_1_15))
              (.leaf leaf_adv330B2Span2p17_1_16))
            (.leaf leaf_adv330B2Span2p17_1_17))))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B2Span2p17_1_18)
          (.leaf leaf_adv330B2Span2p17_1_19))
        (.split 1 false
          (.leaf leaf_adv330B2Span2p17_1_20)
          (.leaf leaf_adv330B2Span2p17_1_21))))

private theorem support_adv330B2Span2p17_1 : ∀ j, ((model_adv330B2Span2p17_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span2p17_1_0_valid : leaf_adv330B2Span2p17_1_0.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_adv330B2Span2p17_1_0 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_1_valid : leaf_adv330B2Span2p17_1_1.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B2Span2p17_1_1 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_2_valid : leaf_adv330B2Span2p17_1_2.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv330B2Span2p17_1_2 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_3_valid : leaf_adv330B2Span2p17_1_3.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv330B2Span2p17_1_3 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_4_valid : leaf_adv330B2Span2p17_1_4.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B2Span2p17_1_4 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_5_valid : leaf_adv330B2Span2p17_1_5.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv330B2Span2p17_1_5 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_6_valid : leaf_adv330B2Span2p17_1_6.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv330B2Span2p17_1_6 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_7_valid : leaf_adv330B2Span2p17_1_7.Valid model_adv330B2Span2p17_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B2Span2p17_1_7 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_8_valid : leaf_adv330B2Span2p17_1_8.Valid model_adv330B2Span2p17_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B2Span2p17_1_8 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_9_valid : leaf_adv330B2Span2p17_1_9.Valid model_adv330B2Span2p17_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p17_1_9 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_10_valid : leaf_adv330B2Span2p17_1_10.Valid model_adv330B2Span2p17_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B2Span2p17_1_10 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_11_valid : leaf_adv330B2Span2p17_1_11.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B2Span2p17_1_11 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_12_valid : leaf_adv330B2Span2p17_1_12.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B2Span2p17_1_12 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_13_valid : leaf_adv330B2Span2p17_1_13.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B2Span2p17_1_13 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_14_valid : leaf_adv330B2Span2p17_1_14.Valid model_adv330B2Span2p17_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv330B2Span2p17_1_14 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_15_valid : leaf_adv330B2Span2p17_1_15.Valid model_adv330B2Span2p17_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B2Span2p17_1_15 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_16_valid : leaf_adv330B2Span2p17_1_16.Valid model_adv330B2Span2p17_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span2p17_1_16 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_17_valid : leaf_adv330B2Span2p17_1_17.Valid model_adv330B2Span2p17_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B2Span2p17_1_17 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_18_valid : leaf_adv330B2Span2p17_1_18.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_adv330B2Span2p17_1_18 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_19_valid : leaf_adv330B2Span2p17_1_19.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false).bisect 1 false true) leaf_adv330B2Span2p17_1_19 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_20_valid : leaf_adv330B2Span2p17_1_20.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_adv330B2Span2p17_1_20 (by decide +kernel)
private theorem leaf_adv330B2Span2p17_1_21_valid : leaf_adv330B2Span2p17_1_21.Valid model_adv330B2Span2p17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span2p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_adv330B2Span2p17_1_21 (by decide +kernel)

private theorem valid_adv330B2Span2p17_1 : tree_adv330B2Span2p17_1.Valid model_adv330B2Span2p17_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B2Span2p17_1_0_valid,leaf_adv330B2Span2p17_1_1_valid⟩,⟨leaf_adv330B2Span2p17_1_2_valid,leaf_adv330B2Span2p17_1_3_valid⟩⟩,⟨⟨leaf_adv330B2Span2p17_1_4_valid,leaf_adv330B2Span2p17_1_5_valid⟩,⟨leaf_adv330B2Span2p17_1_6_valid,⟨⟨⟨leaf_adv330B2Span2p17_1_7_valid,leaf_adv330B2Span2p17_1_8_valid⟩,leaf_adv330B2Span2p17_1_9_valid⟩,leaf_adv330B2Span2p17_1_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B2Span2p17_1_11_valid,leaf_adv330B2Span2p17_1_12_valid⟩,⟨leaf_adv330B2Span2p17_1_13_valid,⟨⟨⟨leaf_adv330B2Span2p17_1_14_valid,leaf_adv330B2Span2p17_1_15_valid⟩,leaf_adv330B2Span2p17_1_16_valid⟩,leaf_adv330B2Span2p17_1_17_valid⟩⟩⟩,⟨⟨leaf_adv330B2Span2p17_1_18_valid,leaf_adv330B2Span2p17_1_19_valid⟩,⟨leaf_adv330B2Span2p17_1_20_valid,leaf_adv330B2Span2p17_1_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B2Span2p17_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span2p17_1.orders model_adv330B2Span2p17_1.signs := by
    simpa only [model_adv330B2Span2p17_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span2p17_1.orders model_adv330B2Span2p17_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span2p17_1.orders model_adv330B2Span2p17_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span2p17_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span2p17_0_0_valid
    · exact cap_adv330B2Span2p17_0_3_valid
    · exact cap_adv330B2Span2p17_0_1_valid
    · exact cap_adv330B2Span2p17_0_2_valid
    · exact cap_adv330B2Span2p17_0_4_valid
    · exact cap_adv330B2Span2p17_0_5_valid
    · exact cap_adv330B2Span2p17_0_6_valid
    · exact cap_adv330B2Span2p17_0_7_valid
  have hExtra : model_adv330B2Span2p17_1.extra.eval (chartPoint p X)≤model_adv330B2Span2p17_1.extra.bound := by
    simp only [model_adv330B2Span2p17_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span2p17_1.signs i (model_adv330B2Span2p17_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span2p17_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_adv330B2Span2p17_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span2p17_1 valid_adv330B2Span2p17_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B2Span2p17_0 p ha hb X h
  · exact middlePrimal_replay_adv330B2Span2p17_1 p ha hb X h

#print axioms solution
