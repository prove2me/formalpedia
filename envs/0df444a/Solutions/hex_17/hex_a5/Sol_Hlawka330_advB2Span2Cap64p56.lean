-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p56
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:17:39.759234+00:00
-- url     : https://prove2.me/submissions/ccc465d2-5e58-47ab-a0e6-c358f68d893d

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
private def cap_Hlawka330_advB2Span2Cap64p56_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_0_valid : cap_Hlawka330_advB2Span2Cap64p56_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_1_valid : cap_Hlawka330_advB2Span2Cap64p56_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_2_valid : cap_Hlawka330_advB2Span2Cap64p56_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_3_valid : cap_Hlawka330_advB2Span2Cap64p56_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_4_valid : cap_Hlawka330_advB2Span2Cap64p56_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_5_valid : cap_Hlawka330_advB2Span2Cap64p56_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_6_valid : cap_Hlawka330_advB2Span2Cap64p56_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_7_valid : cap_Hlawka330_advB2Span2Cap64p56_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_0_8_valid : cap_Hlawka330_advB2Span2Cap64p56_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p56_0 : ChartReplay 128 51 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 366599267875236570843029738712532769641957950944419445112837850262645391150361832331473317944759228770617672555231305523049914568021881194101527029782761602179765145967281629155628887088015625392352871266007656457413832449188951574792217796727866574392631580413071361812190508790787214890321277029806711968931371293386384376004372451414554164653602167641729541792780559137811715056037437879491559814633547912246783847523202835420671316808053617327340401501894378897994452247965944980072186786479100029017589924452095940580340743854464633222387653529310713790483179876221732404782676530916520552273244570316601824761313672988458903478952500787109012530004328437236538193528526478841672780152343528598200293479232302286772597064911303253670594144421255184082328879267192301334896353478882346482721171021591277900067908136956489721015974651542908203822853406479477647646635795628785377216705636815899162040119138184524128117709199064003026949878499437407193616225295422308196660600717916248758632710790272987134297120775791190323200648616927173800302903979886698491768104839932831649523636573934452258543547866191576554232812919675566298332546682017831203952324546415536909901658028925379535688366251916617470984885328677050793186762693010532032346662271340946307250662121239783495696541213535724633689676024487679698139125 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p56_0_0,cap_Hlawka330_advB2Span2Cap64p56_0_1,cap_Hlawka330_advB2Span2Cap64p56_0_2,cap_Hlawka330_advB2Span2Cap64p56_0_3,cap_Hlawka330_advB2Span2Cap64p56_0_4,cap_Hlawka330_advB2Span2Cap64p56_0_5,cap_Hlawka330_advB2Span2Cap64p56_0_6,cap_Hlawka330_advB2Span2Cap64p56_0_7,cap_Hlawka330_advB2Span2Cap64p56_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p56_0_0 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3830094962390775212628054084479564212793864599950696538499792669619783025817544603411991466995688595516858005742657766436004892431249391716324044797299715306441884018480784627202270635046560505155307097093578138737645066668329882330279442583380096 (-220568885983012521/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_1 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3793422732342064182292187272262828562509459494091600130242998928045505034180470669607768129446641844861339931940183758333981879697507600704517661003359815264443330012440149615758961474426486356512220679590542857916259718780748526551658552546873474 (-27307123671747753/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_2 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3743477220485283669800837312323728683257970191228798504607796665858881849757718983627280821767266673821189644284095042465288794030120990285229334932648598330648109885036104905945495557427890474309358834976500721374441018589334026933634325575139456 (-43116141942866427/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_3 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3750658593888701501117028089169911855427602526639422173036662937539172003630795019279354604235717723912809845503803374312325567832364721112278159226037365349247411929056092266841354102812966465780703127081864071474176799238396604492207491751186560 (-8639770894847193/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_4 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3483401892584944955486795744992592837264570935641747218744013620090718705007509565026421750816470614752133458031998401049230260960035746399297401326800463178457616655027476631531513204047489876543745203634767659503050771074284243864365581409226880 (-10030169979184647/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_5 : ReplayLeaf 51 9 := (decodeReplayLeaf 15 729280571197778863370198364999264882710159453164250382477988040659921533009415699541476649471148510975943330325636710049090657089985672630707333061801817969506607441236002048927637555303361427847591114741546968236804925936117760130 (-94571251587047691/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_6 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3721689926123682714683189311750091991962023982253662761867865673348842083689662327035981218028730053743426143523701791784964406161509688720901137226735867888660092401075241143078846736135182718317231274995580000245502040260938648986454877016699010 (-13395375910095609/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_7 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3770539174732606694888494801110896820257591415773041919400043329971304402934030521894260857729961487570892910194173559464140020883015028225245695248802009872382909672493397629637015081664421922610727926158591741348517456090855385310349786251063426 (-217139159431050849/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_8 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3799783314843884654467863700878391992810153263867897036199539175501159463640640987684979600698330244773660511310335039329324507159297557512081837827916971931436070830128246555419242289324205630709318238604557308705354280961086206107831425906942080 (-8752931378199147/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_0_9 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3815309604122325198957859104017892193341944928214165455840017466543859414434481590117687699015988894741643961150695290720625420275529751464606371756394113086845627243386023204038942967937746676802846490393892091380700831265889456540379361478402176 (-10985870890288653/2500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p56_0 : ChartTree 51 9 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 1 false
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_0)
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_1))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_2))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_3))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_4))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_5))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_6))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_7))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_8))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_0_9)

private theorem support_Hlawka330_advB2Span2Cap64p56_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p56_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_0.Valid model_Hlawka330_advB2Span2Cap64p56_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p56_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_1.Valid model_Hlawka330_advB2Span2Cap64p56_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_2.Valid model_Hlawka330_advB2Span2Cap64p56_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_3.Valid model_Hlawka330_advB2Span2Cap64p56_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_4.Valid model_Hlawka330_advB2Span2Cap64p56_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p56_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_5.Valid model_Hlawka330_advB2Span2Cap64p56_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p56_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_6.Valid model_Hlawka330_advB2Span2Cap64p56_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_7.Valid model_Hlawka330_advB2Span2Cap64p56_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p56_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_8.Valid model_Hlawka330_advB2Span2Cap64p56_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p56_0_9.Valid model_Hlawka330_advB2Span2Cap64p56_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_0_9 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p56_0 : tree_Hlawka330_advB2Span2Cap64p56_0.Valid model_Hlawka330_advB2Span2Cap64p56_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p56_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_0_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p56_0.orders model_Hlawka330_advB2Span2Cap64p56_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p56_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p56_0.orders model_Hlawka330_advB2Span2Cap64p56_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p56_0.orders model_Hlawka330_advB2Span2Cap64p56_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p56_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p56_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p56_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p56_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p56_0.signs i (model_Hlawka330_advB2Span2Cap64p56_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p56_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p56_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p56_0 valid_Hlawka330_advB2Span2Cap64p56_0
private def model_Hlawka330_advB2Span2Cap64p56_1 : ChartReplay 128 47 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 31659408460849650822578808169535441625391868773791778598060508586321229544081841015186206049555205411395562823232636122834669658190308911155753546304391950384658863869788155643306277546673970910397737448656093928737951284053484794450557294346123359776369202342527845811739662148003819304293864043057683062665719274862677544633621729491070046380011052960747491269270913626667407517847842426793226709841705139434110120876230072156769422331651106868340130969611302432968793016408988129610208749093377317261919771750964476817650709304547148592083408120765912714140634870816606349769556520569981937797269891313292740889671619419038982121456987828402178397071434444024666604296898170238508755793342690258617101872947639797771573440872198565191004903105291105717353116427281042048569258048136381705520797173410098847993078370805239340796187801440279425326520566954830497496713860594326464520276755273542107351284820283441989901426236642652665931959815665458641240614204935162349401670623630400336855529458011107140134549949835714271568960164617584182302149587591441743406657942210912583904953817907381451528237153706100989748233045662520148346690433343605145925878984042685093141675280125787086881664611609205410005360641048 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p56_0_0,cap_Hlawka330_advB2Span2Cap64p56_0_1,cap_Hlawka330_advB2Span2Cap64p56_0_3,cap_Hlawka330_advB2Span2Cap64p56_0_2,cap_Hlawka330_advB2Span2Cap64p56_0_4,cap_Hlawka330_advB2Span2Cap64p56_0_5,cap_Hlawka330_advB2Span2Cap64p56_0_6,cap_Hlawka330_advB2Span2Cap64p56_0_8,cap_Hlawka330_advB2Span2Cap64p56_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p56_1_0 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3828354897140039487665202000321468027739257714428344139271191657468846097590962760070442404789358638265139006853116097865856575874571549429976487238728986657666981963608834973415047457796650884871922014939198725313626617431091259502092785804136576 (-220468679359662333/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_1 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3790376205107248118917691917874232632742846165748228988499264922577490249986656309496648632049701140326235817221862008634159034049073234691457662439261203137410010654676817497144355924604234099791462120176696917279450687282094688304889536152117376 (-21828154605788397/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_2 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3811046034018852065992301139326579571365561492348400103343133632669236615412273542604455704065976156747130824613278509115031695594310390793972805570393248345873907208809441213093456963271059753903272722626349161621815247441104481382628289573666946 (-2194718873343733816347/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_3 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3727064892742142556792708267541755704604117116968303403861616284363983973278259976228759348636692917737756313635008668461227104103491584640030838996333526198897499154156107583959521629459754296344479901992484494052924934148755575140308702682542208 (-42927110712708513/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_4 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3791983925899650940559952988355296093484409539249931210231718339332280271988376553510406961604628631344095104235146485105361160278802115798717940419697480947071833992910000391912901843386570897001456663711719278603633687640604307951227759614464128 (-109187067354894483/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_5 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3511790937985999702179740996086310427336005795516105810539737870167708524000189104454152933758816379883628972130014259066538391728523037889979743041769248606035777347650615121461921345368335853654709833067314173391348353844823964212671495187628160 (-25279784777305149/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_6 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3290509987821498217460075903337918043562786429460129206154530576460953476303373935422983480884526854700647800196653464196406416257790313950608458137635414830795293769597514571846546572584681830101108272791773748534489910884890776553316543152873602 (-37899014454183003/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_7 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3737885413163097919981175489413958381443628587976997024144077033991528605759694442947440826445161049783088243562208207111179187786984129123896463920210060945266501627130161737408137398888266862565981861059152069228255643825176670000530486857957506 (-8610347597416107/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_8 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3777361413046178484126484697670071849758453861929009333290702126833244457372012579874342581424175463811922598408159309610060573976566738662342965349668021621069154324810862508052810929382376852394035015230775604972657929542716606106012505341370496 (-217532043239842611/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_9 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3744527615086982105110422238619352143024415726672369374607884787950629574501718690064416048563324386420963588679934540611019198704256383705152940465235884972866942888363024841441831967296572361779702835283718874434750261085339363537927731557818498 (-5391029990527179/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_1_10 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3808952928660212078432640842989836914839244993710858131530814175342808063313746263167221522327564539736845641700675910790478032250154624393603111203421171383276143483034210785114348300307320181651560568525056046810014877726936918029515883380260998 (-219351347592784713/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p56_1 : ChartTree 47 9 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_0)
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_1))
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_2))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_3))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_4))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_5))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_6))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_7))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_8))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_9))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_1_10)

private theorem support_Hlawka330_advB2Span2Cap64p56_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p56_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_0.Valid model_Hlawka330_advB2Span2Cap64p56_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p56_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_1.Valid model_Hlawka330_advB2Span2Cap64p56_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_2.Valid model_Hlawka330_advB2Span2Cap64p56_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p56_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_3.Valid model_Hlawka330_advB2Span2Cap64p56_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_4.Valid model_Hlawka330_advB2Span2Cap64p56_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_5.Valid model_Hlawka330_advB2Span2Cap64p56_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p56_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_6.Valid model_Hlawka330_advB2Span2Cap64p56_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p56_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_7.Valid model_Hlawka330_advB2Span2Cap64p56_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_8.Valid model_Hlawka330_advB2Span2Cap64p56_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p56_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_9.Valid model_Hlawka330_advB2Span2Cap64p56_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p56_1_10.Valid model_Hlawka330_advB2Span2Cap64p56_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_1_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p56_1 : tree_Hlawka330_advB2Span2Cap64p56_1.Valid model_Hlawka330_advB2Span2Cap64p56_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p56_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_9_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_1_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p56_1.orders model_Hlawka330_advB2Span2Cap64p56_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p56_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p56_1.orders model_Hlawka330_advB2Span2Cap64p56_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p56_1.orders model_Hlawka330_advB2Span2Cap64p56_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p56_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p56_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p56_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p56_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p56_1.signs i (model_Hlawka330_advB2Span2Cap64p56_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p56_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p56_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p56_1 valid_Hlawka330_advB2Span2Cap64p56_1
private def model_Hlawka330_advB2Span2Cap64p56_2 : ChartReplay 128 14 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 139644990887923841040718251970050987852126084186574337309233279972416368752166011067264131462176054921387285614518025533417267707968533930506023219000898097922721112495535104294525880285444929268800313200126034223028520266690991083977485377525545287056073966373531233941842423606943169253673360499068801176022383063714996419400557746230698895621137712327179821296 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p56_0_0,cap_Hlawka330_advB2Span2Cap64p56_0_5,cap_Hlawka330_advB2Span2Cap64p56_0_6,cap_Hlawka330_advB2Span2Cap64p56_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p56_2_0 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3833359189878053119760186627385382834294140382953856146047873127940504847277531757054867145017954984634114990158727555875716763773709890789197760300060721493050804994787837707329265656212750969411045890912829668630485933764271502302130968469229702 (-8830274796368103/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_2_1 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3753228826936331658028742629884971073145691192486141513058801865586083129947019712329442046562116384140779152306406865878425128378980890763215680872429589631733702813655224210961244573896317378532250993709126466603620341726697965502815543691862144 (-216142292246410833/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_2_2 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3548078142295074503213620292978182988999894548410393181656363616444888593992192425067284569699033469316818185107967583710478258894142487564669391938183556783138683137529137188521084256070934097297318495521491267519460700696309380496800667204464768 (-102164000568863907/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p56_2 : ChartTree 14 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_2_0)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_2_1))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_2_2)

private theorem support_Hlawka330_advB2Span2Cap64p56_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p56_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p56_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p56_2_0.Valid model_Hlawka330_advB2Span2Cap64p56_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p56_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p56_2_1.Valid model_Hlawka330_advB2Span2Cap64p56_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p56_2_2.Valid model_Hlawka330_advB2Span2Cap64p56_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_2_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p56_2 : tree_Hlawka330_advB2Span2Cap64p56_2.Valid model_Hlawka330_advB2Span2Cap64p56_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p56_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_2_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p56_2.orders model_Hlawka330_advB2Span2Cap64p56_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p56_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p56_2.orders model_Hlawka330_advB2Span2Cap64p56_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p56_2.orders model_Hlawka330_advB2Span2Cap64p56_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p56_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p56_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p56_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p56_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p56_2.signs i (model_Hlawka330_advB2Span2Cap64p56_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p56_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p56_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p56_2 valid_Hlawka330_advB2Span2Cap64p56_2
private def cap_Hlawka330_advB2Span2Cap64p56_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_3_1_valid : cap_Hlawka330_advB2Span2Cap64p56_3_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_3_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_3_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_3_5_valid : cap_Hlawka330_advB2Span2Cap64p56_3_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_3_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p56_3 : ChartReplay 128 19 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 135426327356090750000662675539744159449578180846286507434527611513826163845435007555102942425593164799997344302374433464227421469175672621731707126806846257494285451494891764302381971401987285240364742299087170834288479355920967036650238946168894930319973523224437870115288544422088908236258989808625409828450063561777578520818561647404992829441418517330535469506784665784532993663726352986813886079419539649147635618780295431699658961029981171952440779561874396779842676653703245880586841469 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p56_0_0,cap_Hlawka330_advB2Span2Cap64p56_3_1,cap_Hlawka330_advB2Span2Cap64p56_0_5,cap_Hlawka330_advB2Span2Cap64p56_0_6,cap_Hlawka330_advB2Span2Cap64p56_0_8,cap_Hlawka330_advB2Span2Cap64p56_3_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p56_3_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3830596860711507140012956427767943235546770903450823388742882033070751668409189901522923632721288550734830347386245751360611307069877360588215526122247714668851858551229508301032629713111447332035952142508920726698496661649744371832388026903101570 (-551494468187672842521/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_3_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3497020348327641183595695582530326364257523383640004220829267757630793066628277022491873313148176036136066545499930232224385318116063834045942086757396113794324827916556957092017542287072438969831658213180954391567028344924859291865214879714300032 (-25173458036211621/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_3_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3670064621615375612836772933177577888923128724633821084576780563856574230181471572725694087263854057988945948033780091854684887803544953466002926415793528441632230122800568689456094433167554544473929228134845000295572158276221377474280395194912898 (-52838249918497071/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_3_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3562294843957670792042437002036873885986870840892061244318272090970935991442528593506840842823204201393706018008586935380985531648693443466041990317506137238520461239605967025235322538578744462582330454183875152377757802783988192655937438185459842 (-410293437192082188141/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_3_4 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3592041351234443898517200087582380154340057492446612934079024616121337878392034032610278600944438321528295313462761166931482020304630706243842791738697321584978196974824056713512375298736802209074493616024482175084200661539735956991215703467470976 (-517149423602617940121/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p56_3 : ChartTree 19 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_3_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_3_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_3_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_3_3))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_3_4)

private theorem support_Hlawka330_advB2Span2Cap64p56_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p56_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p56_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p56_3_0.Valid model_Hlawka330_advB2Span2Cap64p56_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p56_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p56_3_1.Valid model_Hlawka330_advB2Span2Cap64p56_3 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p56_3_2.Valid model_Hlawka330_advB2Span2Cap64p56_3 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p56_3_3.Valid model_Hlawka330_advB2Span2Cap64p56_3 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p56_3_4.Valid model_Hlawka330_advB2Span2Cap64p56_3 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p56_3_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p56_3 : tree_Hlawka330_advB2Span2Cap64p56_3.Valid model_Hlawka330_advB2Span2Cap64p56_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p56_3_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_3_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_3_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_3_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p56_3.orders model_Hlawka330_advB2Span2Cap64p56_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p56_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p56_3.orders model_Hlawka330_advB2Span2Cap64p56_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p56_3.orders model_Hlawka330_advB2Span2Cap64p56_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p56_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_3_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p56_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p56_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p56_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p56_3.signs i (model_Hlawka330_advB2Span2Cap64p56_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p56_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p56_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p56_3 valid_Hlawka330_advB2Span2Cap64p56_3
private def cap_Hlawka330_advB2Span2Cap64p56_4_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_4_4_valid : cap_Hlawka330_advB2Span2Cap64p56_4_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_4_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p56_4_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p56_4_8_valid : cap_Hlawka330_advB2Span2Cap64p56_4_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p56_4_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p56_4 : ChartReplay 128 80 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 6794562638945926300988460423633615206826759418582059739816650952575154075587421814942879179987923034100696016450665394443255861213653549561351161394119659343376591384785574850762320773312604203667243247135735590382272649763888454874778625656769529115516079678061223076989690056290683633285156643364433457978252598387572930232356395829499465865791492532100202845372436603470292891078632049617813504071844775050743294967104565124594668412092798005164805028986194724788741248309923415041897462302865083969188069752039052244572994902254711760324338136806740217305790857171358843016069176165211002567147921063645284418864865134378439929135309662304534659014172269167325291538715620305312580091170124587615308081787574821097206779957300507727718824739482808928004056554373001799805787918879548177763925552819404706761744871030413338321978680982702767314846998938659118645150382338447571457622567603063330571351057244605306484352778575474300481609436512426930476044130414074923319902810490627003381532416841422658328968186313426049644404504361221631646343499754202054575602128887444643252356914437266082564913547631883149564402810101960469216938341848465257178791730780383761862912896360807108479278478351509368113608467951220519758174065775894080550191269172186486312719810093358033240922870391240708996407862932751465014180607333821148132112738011611692587404150178032992734878044872903090209529938812511809912359082063579882729946724660620307362926686102666206802082802851206747533072666427495804385202028509926401899770204458859960238995450188941060763064455045126303278478384490467457761798885475976145606796058373699651131914536809571626362036881512102166178357169735714770260760064480065155767725200233143830038582268254918668390943268163886316584374197787014197049643996279188270490465194352744857979499505120229010858788390134993318035320638052475775681143751858627609843897651311641505447555535971823485093556353173125318129529106017290117751032898058960297179041884619740853612597758880694326107520026381402583757676623382417035783560791341132009234671766610260287321 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p56_0_0,cap_Hlawka330_advB2Span2Cap64p56_0_2,cap_Hlawka330_advB2Span2Cap64p56_0_4,cap_Hlawka330_advB2Span2Cap64p56_3_1,cap_Hlawka330_advB2Span2Cap64p56_4_4,cap_Hlawka330_advB2Span2Cap64p56_0_5,cap_Hlawka330_advB2Span2Cap64p56_0_7,cap_Hlawka330_advB2Span2Cap64p56_0_6,cap_Hlawka330_advB2Span2Cap64p56_4_8,cap_Hlawka330_advB2Span2Cap64p56_3_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p56_4_0 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3832838511719797573309883665341030871453346258890714909236777154327756592140843717188922548594442605799524691728086586107478166613640377411002721151170922774952590278887226254648326802595837436600413888825132505465645523103349666158023309618774272 (-6897714925137057/1562500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_1 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3753985047495041674427868648415198361837091633069854333637901583083353055929711766984875428416417780450121782831494688936252572442431335982977418327440450656965552439314939650901083833624322818363151541408076242105523648844160248869543602877915392 (-2161858394541051686679/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_2 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3558834092373143007840689825893158920963406514160833278156918662110114725162673169168864197400561684918143960946351801090676613270262213744303253613060559057455872128060477235501244507332912386316709327832614749224445583311425201278271469487538306 (-204947417556640863/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_3 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3688591673670200582507727018344440714254241900138395621306785780524987413326642146104861381107973125744693488726079390103439664737042176331620597346083357246420258719105050124941646972172612665700910590984270937113936085866499816398426282049077508 (-265524926203046923899/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_4 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3736199499482697210511880904110733084986391498375419442529327601956758361537502236477613299920033412170225570087975367787535986230460359872575617399083190039315807272633942871916521444521912178653053728580068067407863322968950023244489747745669380 (-21516159959715699/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_5 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3725598111895428557875401287075838844307528210059432042995971305445944619333333384133920750340213682351323372679659171631037392346204799335225986903248415808234446753271046340936351777419500601527134642384905095147026638707035592191316049784144132 (-8582043210166863/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_6 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3716000026057925307130201241422730489666440509267013246318471758559559787786986057028767082447206133250955522368331616390556367558967698557116794753141604565530811912240448728296062992084472434496750262910559878583447572266280092111866364979986560 (-53499585859694877/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_7 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3827098679686588877113865701536150755314759358583771590323359992855052207052680637854712082873138931120666263369873252178465498669984970242139044784797878022570123312418548170100136317482895450025010772630202284840852165521191112053160354255421704 (-550990824625762394841/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_8 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3742807501785681172365585906063961740835035598660904529405610952134986043350144327462003905358657643455985955212399215986650867765674038949366104079126304607166712160605187589668832624655129313010150793256587682529187308417757248388556479710822660 (-43108428601048779/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_9 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3713686303190510582657907050865929947799211362399320836091884728282645283399349923165932068178985756016855534269641423519354089235409310299311057965541384826151110313844744610353082571104411002937320031785622735361014048503212561999030263767040256 (-4277301986704209999/1000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_10 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3682557355030827030545637954984137464892271250319093151662147006296006465907402271535229377984157830552813158748333437330385861214456397618142064254269541269018240656842758891351869743791761108064340885043969887366181904983105027438366070639018113 (-10603621627809287739/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_11 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3729617934815063414888833926900911816349958449799245541785086748384255547321007165702030452043107935047742979774479886716162825844541932587333692690504112167112626873128186442223551759225579402331930503153464436710614724617050513999495636010688777 (-1073912892724046445723/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_12 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3698589163153460260951361341943925815869917224110190367686210679095808453859849823798524475365610872133400841030013745607855520088667201784729887315259959962439837782666340698937341838315953993997577575700682607401368243222750767206056053044039811 (-1064978410006348147659/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_13 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 2601849647157552058179496635832889782380053445165656244241670161309876373107342750895327464105263575336533619400966141652151923113957126761339033491465881309648344858422113900596973469034883871020964620116370636150024053736309653348142770187337992 (-217236929997885579/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_14 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 2214740778137575676270973243963031284556095933065431695562395817138414337444935104547647754578827350230986499607625613405460788855499410659901832101106018888673558313159106383505373355853090785484100097205798620694934822155297226550108043693457672 (-1094511666210953027511/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_4_15 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 2333385748725199218864076479358073083565319915618155216030037788709729309204984659363800397016003772072910417016767558796892001550329019457231984914579777870844012213741943412672996980612588414064807822873457827085735898085201912410947296273760520 (-68099331121700033019/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p56_4 : ChartTree 80 10 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 1 true
                (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_0)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_1))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_2))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_3))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_4))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_5))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_6)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_7)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_8)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_10)))
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_11)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_12)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_13)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_14))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p56_4_15)))))

private theorem support_Hlawka330_advB2Span2Cap64p56_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p56_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_0.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p56_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_1.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_2.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_3.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_4.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_5.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_6_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_6.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p56_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_7_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_7.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_8_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_8.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p56_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_9_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_9.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p56_4_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_10_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_10.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_11_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_11.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p56_4_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_12_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_12.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p56_4_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_13_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_13.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p56_4_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_14_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_14.Valid model_Hlawka330_advB2Span2Cap64p56_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_4_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_4_15_valid : leaf_Hlawka330_advB2Span2Cap64p56_4_15.Valid model_Hlawka330_advB2Span2Cap64p56_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_4_15 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p56_4 : tree_Hlawka330_advB2Span2Cap64p56_4.Valid model_Hlawka330_advB2Span2Cap64p56_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p56_4_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_4_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_4_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_4_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_4_5_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p56_4_6_valid,leaf_Hlawka330_advB2Span2Cap64p56_4_7_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_4_8_valid,⟨leaf_Hlawka330_advB2Span2Cap64p56_4_9_valid,leaf_Hlawka330_advB2Span2Cap64p56_4_10_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p56_4_11_valid,⟨leaf_Hlawka330_advB2Span2Cap64p56_4_12_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_4_13_valid,leaf_Hlawka330_advB2Span2Cap64p56_4_14_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_4_15_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p56_4.orders model_Hlawka330_advB2Span2Cap64p56_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p56_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p56_4.orders model_Hlawka330_advB2Span2Cap64p56_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p56_4.orders model_Hlawka330_advB2Span2Cap64p56_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p56_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_4_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_4_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_3_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p56_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p56_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p56_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p56_4.signs i (model_Hlawka330_advB2Span2Cap64p56_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p56_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p56_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p56_4 valid_Hlawka330_advB2Span2Cap64p56_4
private def model_Hlawka330_advB2Span2Cap64p56_5 : ChartReplay 128 30 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 248443422762342524917358656803113910638140381684360519826588309283259245281142107664460150829029229079509752164384513436822210490202517734816758962582776126880724745703624083614617054979852646686752243298837030603639905261566991454396782778053258787059252867500710365624711262266014670604340239982272059932138706777542645558307658754283335553211419722887254502956843548372126555177061431549812034893934257503283505833814018943306603882073664088158303494352026058783840871747240637109991341045742379243705772026650296617317946577687576848669994032026017275322537406593102162726239567438721114649742171904656319573132321720156833574565338671647555429467357457960284209440780681322128461663811640460791552076445082662120477808753059051974573201953620231818671859486773603103803852 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p56_0_0,cap_Hlawka330_advB2Span2Cap64p56_0_5,cap_Hlawka330_advB2Span2Cap64p56_0_6,cap_Hlawka330_advB2Span2Cap64p56_3_1,cap_Hlawka330_advB2Span2Cap64p56_4_4,cap_Hlawka330_advB2Span2Cap64p56_0_8,cap_Hlawka330_advB2Span2Cap64p56_3_5,cap_Hlawka330_advB2Span2Cap64p56_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p56_5_0 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3833523233451873802356513392071352928243782044237721886816320810442875774315008960170932898406471490354628440178094599459313101793825999255734421411276345527634551677837626149980949225689635304962652654132444850569732487293630929487723094169026816 (-4415326226454903/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_5_1 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3552264326965423290205336652786894935188092638292022457734343207516616326884679128207215007092239919307136085515414767798857313549426969515360902952956641524470090224277889538466148404675951356588395994778782469590079155377446589521414714400637184 (-2557113409964247/625000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_5_2 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3180872853559410908288380609833307346568572411651194512297415133898886155964272844707142056477078931576385229673799969023401816477298929913088797312739305577458150736054945113916583518850934753832902268877158937809642811887315890935680541272768768 (-36636250299228969/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_5_3 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3548818656554164003181044133624580677192714575908023615204006143334316466419116447720259911901604389111156122546163490947752109689000887904879547059241562316309498490544148718999488878871690457157371135708554426834020293004569020556059759908397186 (-40874128336409307/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_5_4 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3714581015283360126089216312855119648189215597834702129217306279415063147835773870065986059954796857510856917843489502931000436596565613498399377306648782441504525522738724070732876421765240985236343005475780351254259470769004606099621422858035330 (-42783324499189347/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_5_5 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3688761473615856632377321655153797708079459548350696344996819124124601361363722253827561701580760056601857842913088598676797521107067786126929044743073758749656010073247154156199038115784371219607665539299076591678165787305922383090889953132306560 (-10621485982530087/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p56_5_6 : ReplayLeaf 30 8 := (decodeReplayLeaf 16 3750392758907052596146073578046161863477200352919848153019682666620094535191302431697355609651756994291496730063135805699196573064127298736670463194473232237061030327491766087387042788727740157295839502679501521873271404394847953373615825835774086 (-8639158678550859/2000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p56_5 : ChartTree 30 8 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_0)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_1))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_2))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_3))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_4))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_5))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p56_5_6)

private theorem support_Hlawka330_advB2Span2Cap64p56_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p56_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_0.Valid model_Hlawka330_advB2Span2Cap64p56_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p56_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_1.Valid model_Hlawka330_advB2Span2Cap64p56_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p56_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_2.Valid model_Hlawka330_advB2Span2Cap64p56_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p56_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_3.Valid model_Hlawka330_advB2Span2Cap64p56_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p56_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_4.Valid model_Hlawka330_advB2Span2Cap64p56_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p56_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_5_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_5.Valid model_Hlawka330_advB2Span2Cap64p56_5 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p56_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p56_5_6_valid : leaf_Hlawka330_advB2Span2Cap64p56_5_6.Valid model_Hlawka330_advB2Span2Cap64p56_5 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p56_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p56_5_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p56_5 : tree_Hlawka330_advB2Span2Cap64p56_5.Valid model_Hlawka330_advB2Span2Cap64p56_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p56_5_0_valid,leaf_Hlawka330_advB2Span2Cap64p56_5_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_5_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_5_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_5_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_5_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p56_5_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p56_5.orders model_Hlawka330_advB2Span2Cap64p56_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p56_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p56_5.orders model_Hlawka330_advB2Span2Cap64p56_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p56_5.orders model_Hlawka330_advB2Span2Cap64p56_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p56_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_3_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_4_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_3_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p56_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p56_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p56_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p56_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p56_5.signs i (model_Hlawka330_advB2Span2Cap64p56_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p56_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p56_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p56_5 valid_Hlawka330_advB2Span2Cap64p56_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p56_5 p ha hb X h

#print axioms solution
