-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:23:04.279701+00:00
-- url     : https://prove2.me/submissions/767a4f43-b58c-4e68-97f7-4a7d07d9af96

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
private def cap_Hlawka330_advB2Span2Cap64p11_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_0_valid : cap_Hlawka330_advB2Span2Cap64p11_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_1_valid : cap_Hlawka330_advB2Span2Cap64p11_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_2_valid : cap_Hlawka330_advB2Span2Cap64p11_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_3_valid : cap_Hlawka330_advB2Span2Cap64p11_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_4_valid : cap_Hlawka330_advB2Span2Cap64p11_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(38116687/100000000:ℚ),(27118007/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_5_valid : cap_Hlawka330_advB2Span2Cap64p11_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(6788577/20000000:ℚ),(24557683/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_6_valid : cap_Hlawka330_advB2Span2Cap64p11_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_0_7_valid : cap_Hlawka330_advB2Span2Cap64p11_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p11_0 : ChartReplay 128 90 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 50890266149073989864627720676347812284295222963692220545614620325803453582436857109237940677345314754574492518537038865535799643241789489379561561937277560096829907679910038325852017904612608636028689734686393008938989779896474173215599243431009761062115953419862817698403807217027051386281614339586275118382595241085902002191127710052518017263633221078682064307847219940957224004863011505999089692806328894962729284502021895167191114368200208771129753782588723919850195108042692700914092813694021895930386326959517467044969560237719923669069912814120052299338160502021552080870216254478336108391426665558439144078029520307351390103493098218484572324556164755719262181702133609746579965788503375264783415239648947200694526444596069233048637796170841680000191286474501423434766824149774369561729020431046183313221869552756268120272815092728106647700453222423662190906699008828436260939730493587825402915060270178753996818945910905163006370267595093318712712114028419783661990681471714662824422726113797580447523114999795529485508143777101115542545310458324184460175934038964112281919691089252196948506601116502513024646489160173510738027367562778141102936357998260681274417229719109900751977768393177177085061632965979317159266657136359126193794544872238793839755731589673836329853215400216854926797348603159955892007371467470540590912881252765177057046853670786890605666928714623816983123267503047413268816111514491443647475727488628442628355308459129928002141444678260292481637766247738906063450241511297692629292298040048027955718838832058742275934765608915169509187904019566073327688894233165773013383245254392922452856613026102524368481380313899616376455310053518270942707535103964318312953215160785194161496431924477404779801206100031144285946344677976605823923922340645452050330036671751763987286169515197635558927290768071169328485570008187789760931619849363915382002792128794819350270080773308939299245782112978136216764382774410815142177004721459899299103783285898033821748303194465506751270585250841165358516850010395902879195254302039569385966162876681039587556274605985671118413516835658049562178100295215474292612801697782638933918841810978373938552287485673675544530104224824881060807089086615184041607866172118959503054913206463111292165800715528101574462260304843047457630559416643170761939105601833605701121317022 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p11_0_0,cap_Hlawka330_advB2Span2Cap64p11_0_1,cap_Hlawka330_advB2Span2Cap64p11_0_2,cap_Hlawka330_advB2Span2Cap64p11_0_3,cap_Hlawka330_advB2Span2Cap64p11_0_4,cap_Hlawka330_advB2Span2Cap64p11_0_5,cap_Hlawka330_advB2Span2Cap64p11_0_6,cap_Hlawka330_advB2Span2Cap64p11_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p11_0_0 : ReplayLeaf 90 8 := (decodeReplayLeaf 12 3520518330814747518156621506959234203281911630488923953790403678509541628841580330593516819968040741848964680769993264896970980866460444052125404085383799299106574506914712071892828416 (-5419138342356789129/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_1 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 766955828243294540655250198474606491348759738271967256116151473861147574826460165852861667836834087540318606185933537279584877110155032921840455298284039609024937335552127197403675386403929302020507632119402705339202977590792695285847655152951425 (-212491176502093653/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_2 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1885807521975886649837677697723934543721167645040370382934582524259981086549523886156431249631075209711263238023403811250135249506433025789155046192380060878645255203834282939763500567124803378085064347164193898862800605120367990499639388058329344 (-1101987641732005749603/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_3 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 475064382039644815628001186658688000063355212760443134771592638808310633357493974988411672094687117144901468310728293919552937335067945343891955394131011657267116227630561763830785816726090291545915349767068915736476209142796836774289342891634817 (-1084733480674377891/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_4 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1620841648286863791132112838219109651016495928673960824419858681060868995137774310421347141683117156093604896095947406757851525104861026594284733115022122456841323437058184253528941896913170856439663416309506746934160994919532122230721071889711363 (-2202930564735190759773/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_5 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2466562979549068338240662483847532800789457796131042031448062533112240222505962786207396267208443629504128271107399904396629162529822954607460008520973705790629624196037525287036909749310976794512051407243873024281564806072931567915419634771624196 (-430251121794403604427/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_6 : ReplayLeaf 90 8 := (decodeReplayLeaf 11 976917117553718708766929924055935684619500345764329349679914799144074143748765678134851471027986640607669158605597468556122344070612252937280877643226439659186443190531 (-3442946706261984933/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_7 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 691949365548475940365409576745942447571574489377819550397562560752339596460584171835476769012558281266577888957638409311743380697372974599516363696809689410460514137439432584367533677108293930263022101976800607680690054273213688965994472021799173 (-1096884251361482771847/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_8 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1578565004201179724485887633242371616976230081049639764810504235961795343050485518389030512907600402793819046718399865272986298511961795744410888085671237926439031612742684828662435654659801349664756445315310340655963732814402307741732227800494342 (-16959780707318881383/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_9 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1538179393380501422024895764422298623825982331144803684003565433875846576334527595948000586456768284681133455836623180640586777938034376230936771608205186924177571126852802044809815922696217158438711963246965229836410439184179711500523257659134212 (-68887586245298570529/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_10 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1974311869168050867323037126093579721617635776197913397060812914670550489969821250615373115733578112361016563021041006278264526836960563567432923244156612032423724925718679735735584402816872688457250589768119894147585516746685262245341171245580548 (-213610567847529189/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_11 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1603833236519126855345084122661936604506528282129836135508582388899816962321105092711471851006928137160060972241034263323426170688644599714989493354948118008330525328681278878254452472924500052063095603591386989340410220920249693916940022912057600 (-1062107379721734702027/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_12 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 331550739061419156641237815630613869083481211622986346975282218085626404574490855324304096549190221299801242978972475099708501719146653810865214456643824066280579282053367865018495883148855119786504667531683139660650787146270415244520421695357187 (-2175223625298805328661/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_13 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2400083813342785875611296989526730122545782259574230773189516579036132195281732881224573874450671630487860926421423689859172965861821410217794817830716525037762975755379520677041417427816205848261276974158485395615350558302383537836191320443744385 (-2147719038713902424157/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_14 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 736415462591968431447178323775677710472078463841343895044728309932950639276645995939491757430464215771306852365225728511927014352086725608996252271715463259358347867349287816026863469002460586962176045838975070734279461586207107625263491393413379 (-1097954305907853692811/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_15 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1575690855558225864634911971046947980303659620742012820402398092377926905717890865368205495469089779911714297008486563945099452334761781148451549529011061620156756127810428724515615936650210432282482127469799377095361544282492788836776453388247299 (-2170780188126686152671/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_16 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1412920038991706007872123129285553980130063349121692264084019232436385762267764865319361778123721329261797799218217439044334684269294011051366442622225138887974332443520220205166168861808936761546808383246101627128860647778536580385733253651075331 (-68902735179402476523/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_17 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2524946394825893477920494275861397469538888385854516411258402840715121767110264845192610794380553666942616621394966375771492599010915512999276946592998653428579457052341915603410979255218907237002701434309580071559482748772305622388460676540731521 (-213899997110616213/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_18 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 644154496721750068261255450823134192479033490484614155124420280493941317583349568299311069642527155279291939035995638980256947009348666886596945601870618807082492493749696375005997884834024287301145510669178660575959308236089483868951425662419073 (-87041762661593173293/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_19 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2068193240686252279082878195418134085132672723777863613258061942681580176165826689113444758274579872524506977222316771271715474592290425713959160553239805670853631608131260843996855342194501423741515374146488319620063526466830477253816408104960260 (-212950976591401632297/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_0_20 : ReplayLeaf 90 8 := (decodeReplayLeaf 11 1753125610525316837872873211494449038070095093482331858821446613857822782475519054076547456224807422196948596731129283151409626603851737151029235265021410784376817910020 (-683820402929380317/156250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p11_0 : ChartTree 90 8 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_1))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_3)))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_5))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_6)
          (.split 2 true
            (.split 2 false
              (.split 0 true
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_7)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_8))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_9))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_10)))))
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_11)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_12))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_13)
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_14)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_15))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_16))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_17))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_18)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_19)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_0_20))))

private theorem support_Hlawka330_advB2Span2Cap64p11_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p11_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_0.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p11_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_1.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_2.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p11_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_3.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_4.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p11_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_5.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_6.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p11_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_7.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p11_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_8.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_9.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p11_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_10.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_11.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_12.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_13.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_14.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p11_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_15.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_16.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p11_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_17.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_18.Valid model_Hlawka330_advB2Span2Cap64p11_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_19.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_0_20_valid : leaf_Hlawka330_advB2Span2Cap64p11_0_20.Valid model_Hlawka330_advB2Span2Cap64p11_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_0_20 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p11_0 : tree_Hlawka330_advB2Span2Cap64p11_0.Valid model_Hlawka330_advB2Span2Cap64p11_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_0_2_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_5_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_0_6_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_0_7_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_0_9_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_0_10_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_12_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_0_13_valid,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_0_14_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_15_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_0_16_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_0_17_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_0_18_valid,⟨leaf_Hlawka330_advB2Span2Cap64p11_0_19_valid,leaf_Hlawka330_advB2Span2Cap64p11_0_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p11_0.orders model_Hlawka330_advB2Span2Cap64p11_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p11_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p11_0.orders model_Hlawka330_advB2Span2Cap64p11_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p11_0.orders model_Hlawka330_advB2Span2Cap64p11_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p11_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p11_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p11_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p11_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p11_0.signs i (model_Hlawka330_advB2Span2Cap64p11_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p11_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p11_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p11_0 valid_Hlawka330_advB2Span2Cap64p11_0
private def cap_Hlawka330_advB2Span2Cap64p11_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_1_5_valid : cap_Hlawka330_advB2Span2Cap64p11_1_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_1_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p11_1_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p11_1_6_valid : cap_Hlawka330_advB2Span2Cap64p11_1_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p11_1_6) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p11_1 : ChartReplay 128 120 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 17222083134170330583625847734298336211924186871894069038676416461429628046281036039842942513053898760451928648425593861183268844009919334904891468635414867248718043975196879908678183017038249707686774048105886271755660914299387211042062020783845356401912440027834178545447585642261859864242995469786204021680295396632106982096801932117699021756105796582997049367908909447571766786793897077139006406308899000811440382615023959886030502804047097397881460066139430231439923164198865310353964132902966302279861595846438384105540360673826920224364642449283597488802972339587440221999914420992363673896478544744202164671985727724086252868403373500690654697552068902194652273555769662333550266076218817467960120133203749024760080126148671263415885986255553080976002788451015559812582001421701676473783801691075246334144347875916931275370305703228589270580132938532930441401935282960784925507433474569017167737605064540653288854001992776582275784401701219405232283574916685406203267834967209512778319949087443774100215592303523820612877091299266688014470612774357241818761665274166729872390649037834355940718445548753132889958600269723331019312412716473470176095890126643233668813871911985441865010014678472882073310851734198464843121170420425522400542106337509410981693091679428412397311371272868787182415605009438941472101197658660688248442360733062240271965081289188314985812608734570197709515271578703551485243043830429411042234623502732542163464451384893334981537117575819951081619819253970546763804607776686840415043783806260509705245160756940096391983948284859973872549318923327451347032713828703354568134699653974468092008236575041109755748164403800634256346382381262049716404893828753763562445094786522847261519736633631429411750598188334103909000377519362264992621504598767604200719101659425708994683229018465373009718826426438610689312588238265760981748922380258695331698309851304725563848507807001692424339276783301860328629525088428406494323604700142714934384063522694481546079649648189491339288536301191197776648402432975163795191186899634088079243831946423391721391843499254289011656131399111151573027534940496838105760747076337633582591904444831228556038955221191090806639930207118309115488544030327966208434060633514429876579934191675197930766656737515853314003038602023667129723272490847186548634295831500122936663006020410188779763551053865488926017038625344705365051711491282310257413975500173531557768607770247502598205036607681586804234886492463059030529431468326454956361911479676323579858671506785741638660115725919359287038989630209608681398795837396426200959538046827967656375485987541030534765593320713040620264264485821650395169238507431072532029159334880747427239814798994493433347815450893471789792895378092205561964012673806340557926935091690093361289957322318924400405021121405212781894577603462541520222649051138026587002891306715083173773701562125664090322296632311343257847469194666914299379304817880290882818505801191189929429934790439787436843581571603042208939673869875480426965975099381537399321730537066462941415390238709708749291273696087448457505925992788484671241503809443 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p11_0_0,cap_Hlawka330_advB2Span2Cap64p11_0_1,cap_Hlawka330_advB2Span2Cap64p11_0_3,cap_Hlawka330_advB2Span2Cap64p11_0_2,cap_Hlawka330_advB2Span2Cap64p11_0_4,cap_Hlawka330_advB2Span2Cap64p11_1_5,cap_Hlawka330_advB2Span2Cap64p11_1_6,cap_Hlawka330_advB2Span2Cap64p11_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p11_1_0 : ReplayLeaf 120 8 := (decodeReplayLeaf 12 4713413957370741675494934721217287691927337242810993016869430952465112855874466333174315031769395157824618714557022972677632498111322041924480168748975629729004480853610014871930732800 (-67774014373662759/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_1 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1472812040440107267283097268006863419186582248442083779423950233645805513489137048391771737105052112311132083860103383282792601895868792268677645539239090872273282145470695315041037254592713545183734230241240792176960336943279050275111712018858242 (-2207191396411780564389/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_2 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1503259652968794164954716732181498097138495512770227910017106848670843432157437700204611627825026301045469873783279577550633747690643987343626616154053368047906597704212726989634985620589327981492722756136213939119522352525113827211111945572122880 (-275840196230264537727/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_3 : ReplayLeaf 120 8 := (decodeReplayLeaf 11 1457559303819179202405809596019005697429553579503396926946398684668819179077111349111980133063217146398861886488210923273893634112850316285288991824660112892069651349762 (-2200426802844498905763/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_4 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 271593620284571719555809795613087057478462244693303274797728960707125153197449188640995934987355743791121167786497869674878986732784110510501322558345249932164082918025295509362254760140385360989514186605943677756272886731887663795380124801528064 (-428778264435105388119/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_5 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1488737498941923193670112523160993737318112909711455068083086991470150515965774575777370386604450887414673795094679931231987720810146985027270563402566606608034434521610478684781471193765355235635900979787691010703517237511443620841065457468768514 (-213983498900351686953/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_6 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 2510750530708400426465795013762053033768642070038800443830528002884766458418142610270701246552034227126273055623848270654149388872724192181651085649706636869981655595942071544804442208940578621496404057123908634999576303112759532431838283962548480 (-1103609213421205485501/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_7 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 2564114311604630241412224847378512507200228052915257026932952405570982791023344318975172848843195821313357350282050531391165730352599158408735451375861078609017916586490048141347593985020813951133648142418709928529150469057293103601037811295408384 (-27389940630998517/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_8 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1248072161976275625135079028431444566244117507767692003271847151006136420507606814010646988252073285208585737453015138338365876832687241126679259917132560574115567918502794787025677704209913885082544718251728680624726885830208372881909839391285504 (-272897710655588772369/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_9 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 2401259936482248084576937421560447377550929593856635317816788777587443064984252509464706540874922186747914563083589335970054228196485363110436719282654893250505724241757941493564681400725585508519512860688408273364616725375826727965583580727496960 (-2180229777463356147801/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_10 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1420431895860453395769401931788442191512400904777269939480914445808045305159778157438938554025029980027796902135411075853292819188753349929052850596917075905375414513899686119898644466416610617086656778808279010693697105356145179787196695176311040 (-2206994845458336465567/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_11 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 951469320777963802010436548903830488158116498768923654218041145139932678730455268355135767797239554977771116760835080140888189745711850873118183631323618286536083712370997586915849752752562668244651183002516728101864015305281488063217515505279234 (-8724500359306491/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_12 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1416427414583401031920532876567935343543597429575991052157541226943270202042164773959961392138561465121810734523200988041565797530220438336649775047298482419171207616188856174452179460549186252429106336285616076516070874047448670850491359482765570 (-2197045026307175117109/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_13 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 975263062357509487743996994561442252110708926166191258099190984168468623359022200523639516212215373201139624325551517983862857383234874694245433438136201603905385086750903945857611229294556362919978715397174175348304819535676831683780262973853954 (-549098779824819107151/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_14 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 788334758814744020553833742843310195735902083157593714968034332092961873736821477107686541698697664934227941170655647904133656639495683634273925311449597768462648607321416204721146264742637258364968529121243548480969087993835264992784328817111298 (-8588999909612665389/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_15 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 849517177337495681133554737340554663449643910166174101547590330749129858629566966724949034733758600373773435162552634180532834533274350951954884581869237585348817758101010583500358300943196319460762173196327626652091541757467151501499031572070658 (-2197084908428918475669/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_16 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 278976701124583809153031944224292752278837579125975331441735465930615596316048326805685896646746385528520367803972995101551311757126840545832637644071801393930540165578790507773268071313996271751322105696207641490627664714022109586149028072239233 (-428757301220870019021/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_17 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1357190493459167210648917152355490131937343741171247480679429220473065189761057258169508304060846469994104642433081825649501197881721462188254695192143610607616421837548993408632500226543138457716550278141354953530108329442178124680078494655578241 (-2140294152847443922071/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_18 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 2529739681372810796281154814019466508999424031487079833022807965878082053004963851798620793917607050220047899446677283538848230462873732186015723927965002484646180389422290055361458487257464550919161368573594541646649595844919064679697526114611460 (-441437497479304497843/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_19 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 2553685589125468906167180971016869636965745367637489580651893180070954597423696687936873727710385749492705013927637948549670701827623199123592291789960813669411947509062317418796748609269191072888435586654655802915683797686060680519066311790924036 (-1095602331485312366511/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_20 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1333923472925956824293406752179678823167625445026852272767903590560739062022428724832459996925279661663028735034244296205972540611982948443665666566854069423021890543329709420287924295217682057755798925556149569964657506270688380686117309499912453 (-2183017038140109706443/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_21 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 2236955476596165635854178309693554119560030706992903691462295485685164617841139222371863091890312545148306407992194850302950605557970638986451021804568590539581376640726304554332188708598773296849292579394243795375694288228901455402428590125662470 (-2180149925063986248963/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_22 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1271880255415010660271037693570852153766743702986520901912593555208564024385898308875613799006174578514717081777101643151941116230383835528870386318879374565721379488450373617065973255901538003888996661984954178572783826819085931452033020086030596 (-1103205270092621453409/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_23 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 933723077585070083071985228046659724508747619501752154522451899254692348931708151928104729926520918701595543223113477201813819252490123271386036337640592753308634560631763264324166012969799754465913922256179257518357736406756019580450141452955909 (-1090836671095617601641/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_24 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1345202627714624006181171923299488746878577386013283900107427476870920836657996242736923369670133418473642780001103185695178087971491939322179088203568150501205915625343213277562067078849663241799856005093940534038089644600497245044275035492581638 (-87880682292408083157/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_25 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 1368671564059880639872216996844460236071055750074075800236456854949260829258414386054401750645358432032285331550509154944470323402458808976412591543529443831213162728963605308004675572617633796755491864107569499548292566278623374269447819492602116 (-68632928701711888497/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_26 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 743522680381751662324583825146111008223702747062665114682493675614604106334916913786379174364999061426865177489962901671114199073444687721300486751468795638344242037026793820244465004527773110707579862913118202589157435118413061701750177383645444 (-54972841892174239917/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_27 : ReplayLeaf 120 8 := (decodeReplayLeaf 16 731838235340835866013118155934559093953135828738832374902289631453881963574714196164995194288496321535263221202046968126340020251073727262092174495132714097060322761537566353534579121389769878441613655915463467605473342127301081097179771115536644 (-1098499571595727952487/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_28 : ReplayLeaf 120 8 := (decodeReplayLeaf 15 711305528061264798192456392872620054189909006056990375109464629261255731594375594213624407555815928947706551663450179489173286100638666121804289223839643481849180610441528446980887048124133738210273753929138138326640959930720956546 (-2202538638933427862709/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_29 : ReplayLeaf 120 8 := (decodeReplayLeaf 15 1065315829590299396929199423389731210484819434271377842928323091473973501343548199071119878774308967393955174184225530961752074160262155934732219190486006654062013122412565780063901133484698087306207973712588204490897316549187776772 (-2158313823889166333157/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_1_30 : ReplayLeaf 120 8 := (decodeReplayLeaf 11 421982919947924565239631576428638505828984529941972136409863085059851562981010790670679167746895079885629147461570390972159597292627432024297398842315546909698864644356 (-2159887633991144838081/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p11_1 : ChartTree 120 8 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_1))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_3)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_5))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_6)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_7))
            (.split 2 true
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_8)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_9))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_10)))
          (.split 2 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_11)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_12))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_13))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_14)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_15))))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_16)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_17))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_18)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_19))
            (.split 2 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_20)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_21))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_22)))
          (.split 2 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_23)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_24))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_25))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_26)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_27)))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_28)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_29)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_1_30))))

private theorem support_Hlawka330_advB2Span2Cap64p11_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p11_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_0.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_1.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_2.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_3.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_4.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_5.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_6.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p11_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_7.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_8.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_9.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_10.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_11_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_11.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_12_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_12.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_13_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_13.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_14_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_14.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p11_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_15_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_15.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_16_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_16.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_17_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_17.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_18_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_18.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p11_1_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_19_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_19.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_20_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_20.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_21_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_21.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_22_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_22.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_23_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_23.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_24_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_24.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_24 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_25_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_25.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_25 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_26_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_26.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p11_1_26 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_27_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_27.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p11_1_27 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_28_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_28.Valid model_Hlawka330_advB2Span2Cap64p11_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_28 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_29_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_29.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_1_29 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_1_30_valid : leaf_Hlawka330_advB2Span2Cap64p11_1_30.Valid model_Hlawka330_advB2Span2Cap64p11_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_1_30 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p11_1 : tree_Hlawka330_advB2Span2Cap64p11_1.Valid model_Hlawka330_advB2Span2Cap64p11_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_1_2_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_4_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_6_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_7_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_8_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_9_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_1_10_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_11_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_12_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_1_13_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_1_14_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_15_valid⟩⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_16_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_17_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_18_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_19_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_20_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_21_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_1_22_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_1_23_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_24_valid⟩,leaf_Hlawka330_advB2Span2Cap64p11_1_25_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_1_26_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_27_valid⟩⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_1_28_valid,⟨leaf_Hlawka330_advB2Span2Cap64p11_1_29_valid,leaf_Hlawka330_advB2Span2Cap64p11_1_30_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p11_1.orders model_Hlawka330_advB2Span2Cap64p11_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p11_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p11_1.orders model_Hlawka330_advB2Span2Cap64p11_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p11_1.orders model_Hlawka330_advB2Span2Cap64p11_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p11_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_1_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_1_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p11_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p11_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p11_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p11_1.signs i (model_Hlawka330_advB2Span2Cap64p11_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p11_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p11_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p11_1 valid_Hlawka330_advB2Span2Cap64p11_1
private def model_Hlawka330_advB2Span2Cap64p11_2 : ChartReplay 128 35 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 614641706471330738978299379562782471947962907022407522544643139410353670054660039242298926130392043152677995634091458259474090850242164397444469571995533469440567718083349339418903784969098723518300704949006849698606722128270579452216482364450565823865107076247251165199877888399627352121540325924813894868227354816725877713828094522347326894892864305063647981219315744862455917619301579638351798499540678852674718025610325806287697614961908536361147496629041995350101037117608703666367554283823967438728103400792713127134032926572540567151701042010180430655032489809228245737004164546838310975374186451441477086378603230412666052625652587342187190697253338811673993275447484801894806750107612606438953836082750838885883876637249789861274135602622491070062023562505868787211477859674701848625284879681324566320923617346359531450233789347238755529773502517096049038651331608827897348793875313552376608498966 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p11_0_0,cap_Hlawka330_advB2Span2Cap64p11_0_3,cap_Hlawka330_advB2Span2Cap64p11_0_1,cap_Hlawka330_advB2Span2Cap64p11_0_7,cap_Hlawka330_advB2Span2Cap64p11_0_2,cap_Hlawka330_advB2Span2Cap64p11_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p11_2_0 : ReplayLeaf 35 6 := (decodeReplayLeaf 12 10255003736279456904890483073917320381739130120832064474177798088884770898878525739252528436218895641858494088087073430080099875714468658734723937427702092428113818291262186769459118336 (-2161492057929892280439/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_1 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3489309466856230848626650701456857651575595198356372954311979223675758487069193636260927505244875754494997457990059387566688087345320564628133387546278251802319023008736355651855467013081529303305774626683543490342089188844552893943047865419366656 (-10948119110226985911/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_2 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3346651882324689133354862733213234845151839550780563913946352786486941316090494725342941799143883017982971907241992062424802538392704500628552294395179119621317345708425041717000160559764551025032156696164906759056513778905659581870429674667442433 (-27079485392417757/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_3 : ReplayLeaf 35 6 := (decodeReplayLeaf 11 2275090024546495024810919811601714253881393120631457430946952125004232707811076155881136537736375961169616489743643567810254419581527537965568002072459140158350100463873 (-27339163310170300719/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_4 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1060532224390881999856573444721331800577506868076040550990142847172606299325990043618024551682115896135781894008339796181398770273728409783830340717349978064326793745358177122747588915659465038741446743746670847728184024356965793064366701385548032 (-88199194542665813037/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_5 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3056367427599364857657924024460509102914447305100863998388881671858412752121676284077883085031511159543521389960763629854100760183469204910906816296586397277864454182223993553283533809365068362030389608475966119913993772564944816959191115458085121 (-1047874118702024023707/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_6 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2790440890987242126613857094845484527194234540644904000424568295006473351683042899195260455681984611370457688763302591336710241321864141790776069277628101416045907505074470997569785036181746156822816285854504039862791974665579040029069439266197633 (-1095664954897894141629/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_7 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1053061599814507026546247305730216349481645281343007787889762583434895694290562210735353069829314222239604805160925808253208818999140936373681116586516865826737156914126084558085547944565183286658554687040434056801376420188294938702670645074800770 (-44058627590404077279/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_8 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3056844607382217423246821498529963534114817675766719639050426867370669790262322340917182414776783387427403135966031718175780809904538319873848429722255954580828827072173872282150230181508896612107306263039170837970409500815369039597894135569416321 (-1045828954388453313243/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_9 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2792898627338249292911766098854872401090271026673662031071662644443692690446241938681515936463407481648118652220419471693510431216413334339301215041636710758734430571616982828178350047471061990730980044435662639372368079946072733986068269398360193 (-547841043029012171229/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p11_2_10 : ReplayLeaf 35 6 := (decodeReplayLeaf 13 19618972579296899239869114485831386460777999869648607708766567607208752683055868954084664584627389662683937366498006092722131146776727828734799119074445076886560086109054166103182376150959398946537731 (-273819433164487835403/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p11_2 : ChartTree 35 6 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_1))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_3)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_4)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_5)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_6))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_7)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_8)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_9)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p11_2_10))

private theorem support_Hlawka330_advB2Span2Cap64p11_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p11_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_0.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_1.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_2.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_3.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_4.Valid model_Hlawka330_advB2Span2Cap64p11_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_5.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_6.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p11_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_7.Valid model_Hlawka330_advB2Span2Cap64p11_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p11_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_8.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p11_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_9.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p11_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p11_2_10_valid : leaf_Hlawka330_advB2Span2Cap64p11_2_10.Valid model_Hlawka330_advB2Span2Cap64p11_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p11_2_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p11_2 : tree_Hlawka330_advB2Span2Cap64p11_2.Valid model_Hlawka330_advB2Span2Cap64p11_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p11_2_1_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_2_2_valid,leaf_Hlawka330_advB2Span2Cap64p11_2_3_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p11_2_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p11_2_5_valid,leaf_Hlawka330_advB2Span2Cap64p11_2_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p11_2_7_valid,⟨leaf_Hlawka330_advB2Span2Cap64p11_2_8_valid,leaf_Hlawka330_advB2Span2Cap64p11_2_9_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p11_2_10_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p11_2.orders model_Hlawka330_advB2Span2Cap64p11_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p11_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p11_2.orders model_Hlawka330_advB2Span2Cap64p11_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p11_2.orders model_Hlawka330_advB2Span2Cap64p11_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p11_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p11_0_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p11_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p11_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p11_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p11_2.signs i (model_Hlawka330_advB2Span2Cap64p11_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p11_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p11_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p11_2 valid_Hlawka330_advB2Span2Cap64p11_2

private def model_Hlawka330_advB2Span2Cap64p11_3 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 25568561132015901966107687 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p11_3_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 12001755915401892637183654830563915297743542550625257403689077717081262540097899202731035817741412218060341576334475161853662966149647042602490082749924032823568018602755512988861206528 (-1084850795636995400931/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p11_3 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p11_3_0

private theorem support_Hlawka330_advB2Span2Cap64p11_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p11_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p11_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p11_3_0.Valid model_Hlawka330_advB2Span2Cap64p11_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p11_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p11_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p11_3 : tree_Hlawka330_advB2Span2Cap64p11_3.Valid model_Hlawka330_advB2Span2Cap64p11_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p11_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p11_3.orders model_Hlawka330_advB2Span2Cap64p11_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p11_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p11_3.orders model_Hlawka330_advB2Span2Cap64p11_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p11_3.orders model_Hlawka330_advB2Span2Cap64p11_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p11_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p11_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p11_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p11_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p11_3.signs i (model_Hlawka330_advB2Span2Cap64p11_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p11_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p11_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p11_3 valid_Hlawka330_advB2Span2Cap64p11_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p11_3 p ha hb X h

#print axioms solution
