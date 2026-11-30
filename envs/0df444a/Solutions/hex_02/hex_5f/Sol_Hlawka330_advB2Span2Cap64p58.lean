-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:20:17.145664+00:00
-- url     : https://prove2.me/submissions/16cc4403-4efe-4d9a-87fe-15fd5d678160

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
private def cap_Hlawka330_advB2Span2Cap64p58_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_0_valid : cap_Hlawka330_advB2Span2Cap64p58_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_1_valid : cap_Hlawka330_advB2Span2Cap64p58_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_2_valid : cap_Hlawka330_advB2Span2Cap64p58_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_3_valid : cap_Hlawka330_advB2Span2Cap64p58_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_4_valid : cap_Hlawka330_advB2Span2Cap64p58_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_5_valid : cap_Hlawka330_advB2Span2Cap64p58_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_6_valid : cap_Hlawka330_advB2Span2Cap64p58_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_7_valid : cap_Hlawka330_advB2Span2Cap64p58_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_8_valid : cap_Hlawka330_advB2Span2Cap64p58_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_9_valid : cap_Hlawka330_advB2Span2Cap64p58_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_10_valid : cap_Hlawka330_advB2Span2Cap64p58_0_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_10) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_11_valid : cap_Hlawka330_advB2Span2Cap64p58_0_11.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_11) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_12_valid : cap_Hlawka330_advB2Span2Cap64p58_0_12.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_12) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_13_valid : cap_Hlawka330_advB2Span2Cap64p58_0_13.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_13) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p58_0_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p58_0_14_valid : cap_Hlawka330_advB2Span2Cap64p58_0_14.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p58_0_14) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p58_0 : ChartReplay 128 89 15 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 243677338096753917172213810310341926323034052856832869955354548705197766125200660254545024787499800746915171492628089552300691250711344563298542775385896180730321019945431174682692452933518716522220241394315728277310864294659872843798416470256510961585792787352225416657988519609163121104980817036152826769383688669692969079822182897892711306051215561611816378292611287273918965424444228346340050188183963262220736494656374408178494038649667864966214089269542902197643556930574057186109794012197846930934224181350686217310292351984469877861312350342801789433469901042566605331275121426692044816857413829219027018971570076398727791873256333187240420325937658736930219419521618131439388039003636076921482432392868321489122539505948767242965288006293953097846056487256556246728843069480169304855192309955674470138093502431058077584749181032703135147586234326014087041240033927919155332700330188110345568249941462789031521782928779586698301804364257401119852623570086345269141845812625766594125594825272889586915877713023820934516448754334251758074634238298444635720917474652789457571195906923483916615509585378913558572813231027888935223741039790391553258701185295431921356251775327195615758204579472366835764785088819267028688484539827246800047612999019977681987673818808241341907571029257791293931293504810042757557715400772835896634233883649327024186396924331044363584603494150142681270567252132007046324691962011128019379718399174579253912676142499903581149104479111663191237044546833161648613576481425876012809556436221078001440794799707621926842067903805327942138163483660980218317662251925319997859230122200572082396890367877613303218490907822764822994376386889155713437217983292252166657727690254558342114650978570846429750689543290801147099083924648092814243544405714604653293580389535438544377863322649904236002756049151652486353960955877648390697815998941584554107599231254499336039564458027416171705644529195702874332773844137590139171788866741791175798473662459270378062664668052784954699792860666824104086544996235619715245510619160291425478785826460449744651199814449729160907812197789871192461940493507151207037068447253035938169877105302227393214984839935118516411500402807007634097537656513711169360165511975246991555416194959050205229111641150764090503508647150433301055484976876602602520 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p58_0_0,cap_Hlawka330_advB2Span2Cap64p58_0_1,cap_Hlawka330_advB2Span2Cap64p58_0_2,cap_Hlawka330_advB2Span2Cap64p58_0_3,cap_Hlawka330_advB2Span2Cap64p58_0_4,cap_Hlawka330_advB2Span2Cap64p58_0_5,cap_Hlawka330_advB2Span2Cap64p58_0_6,cap_Hlawka330_advB2Span2Cap64p58_0_7,cap_Hlawka330_advB2Span2Cap64p58_0_8,cap_Hlawka330_advB2Span2Cap64p58_0_9,cap_Hlawka330_advB2Span2Cap64p58_0_10,cap_Hlawka330_advB2Span2Cap64p58_0_11,cap_Hlawka330_advB2Span2Cap64p58_0_12,cap_Hlawka330_advB2Span2Cap64p58_0_13,cap_Hlawka330_advB2Span2Cap64p58_0_14]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p58_0_0 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3832716586034015317662412151436435419323480954137946463798463076649347357486070718459215974863669376570099070992835201196680990267484355024866656515098812945164904680303821625065951373691248714511923591389585660684654226275207520344640348273025280 (-44143971575126755449/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_1 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3806716929836029994549023163276271264085843583067816497018578383141105096317789893037904038338412310762403616075314829540505413681017738204143974131883425700337671273943678735868297621321254322318026911273494312627395918020581478697567052369428736 (-54805644751347033/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_2 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3746199880175341128097382109187733705662091611216058925118416453388544539472461712563420224478074577168709509737684020241316686137268977465069506439031251962809039116077213975083955003150613725147668079014548676037630580652319029533850157696761984 (-43147500406958727/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_3 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3752635399698736456623338658805041760864951106543667249208917732961901801760834687881295607329456012424262169554953449377339148243002751372430833692436798834242064952762715703231379920636093191072425806799956652896198528940547917355826209587921153 (-54027028111510029/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_4 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3536293182145969584041439589355728146508732122067214703389016183409068141718303332533527413763721378041734303326544263548857582203267290691780298637912358818870950052424651215696685237555624958391307730918434218658270161343310430445744994651177090 (-203649321314875137/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_5 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3708870798611127672047615030705872479334222939470569307076870945668955685640228448368436752242293479828854174555756835874541765840489053662090888683946205490896401425343244260829785604122985262091970750859457318587382554800569683179818648904073480 (-1334923649516163/312500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_6 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3737016383344588126270545121899799713284800059704758706973909945516621783660738489210841185239924544562993435476626846816419021524576678706127671997089098617005546641789892845732983442201973237545129511356280857538762153710361978228544279779148040 (-43041728315937579/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_7 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3823786577939437620165552666173234669740878869952101077455279611562577109393270691685172281915591560578184774730113447693907668732813694376102404021445380240961333938648765217171950109593975402842594364626497036766183415971663494318184542269538568 (-44041119135089301/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_8 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3827886338891472257058031822515349178477059865750447270504273904989700249108697129311540239009640495534983615712766234336937928019888963129673586876815142943610290701126755464669041954835254181727580366132505969698617631969535981443968513082851596 (-2204416895693927741847/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_9 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3826060709471157423179445219701702874311912284040955882266950149693772925681444618088646643630098549016156944262666056302516950161047299112902985623913923946588058808923419832849118759380687677597301488152278076702143953751498891894649961911353608 (-2754206983836783537/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_10 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3781854456615096720176528142110186991731061528474457934522780462331521192499584885216285642053303562698130999406899628162027485901285532926619103872478756795982124176702566331825545203505559780600897166335757002758221085352734077335903742417371393 (-275839286862311415579/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_11 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3762166492828733839217592018242334676262502616561061471478278057299492038725856418546233720846659576475490932291550668668355838854122753834164546923139528685331312655001273424189139640300387458092659071826785385988751683183165641152591292888166529 (-2708212446541552029/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_12 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 3795660502357579945346757564435408704272146012698656304374450473440681021217712574500331327015600356360116882758421232737662072614607210840461806459142080892869709919945419702653270788622689372064408199825751356714843385807199778184186393013354624 (-8743434381548751/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_13 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 2783699424207875026901738686294591468385151913689644700757702842831598949788910295671414678095886706638384447055188939995257083284508811413506853504142297997147597289260862958197207707221269320251620518480728315940697936041593502291190125264429326 (-109165187079202092723/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_14 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 2613607987342788563782876378702120112816310635627631894991436270621178180732014108497379715748038850366574695978064944639020441511304489673098948430826707265937609257904870605519188744408267677146954951743684873617554772387469606292370244670783758 (-217129393527949623/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_15 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 2158341904609404935652583092416734327931866562908658227272924713488844209336102258307453629563760165306437406935796245546921261558822530737814940396631607211321078554634206039287925015227703809756535149231280658879049161131412926845132983628136718 (-13709896407123561/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_0_16 : ReplayLeaf 89 15 := (decodeReplayLeaf 16 2488044977827983421674375411388708608227543391712262268348518566813518586510615015946188622196083142671126039148608265314210248725920175988232069360431034789256982475710285789249129181756802306653589861759890200398842169882133032895661931161387278 (-546380326261178774967/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p58_0 : ChartTree 89 15 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_0)
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_1))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_2))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_3))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_4))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_5))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_6))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_7))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_8))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_9)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_10)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_11)))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_12)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_13)
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_14)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_15))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p58_0_16)))))

private theorem support_Hlawka330_advB2Span2Cap64p58_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p58_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_0.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p58_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_1.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p58_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_2.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p58_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_3.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_4.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p58_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_5.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_6.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_7.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_8.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p58_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_9.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p58_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_10.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p58_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_11.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p58_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_12.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p58_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_13.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p58_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_14.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p58_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_15.Valid model_Hlawka330_advB2Span2Cap64p58_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p58_0_16.Valid model_Hlawka330_advB2Span2Cap64p58_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_0_16 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p58_0 : tree_Hlawka330_advB2Span2Cap64p58_0.Valid model_Hlawka330_advB2Span2Cap64p58_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p58_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_8_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_0_9_valid,⟨leaf_Hlawka330_advB2Span2Cap64p58_0_10_valid,leaf_Hlawka330_advB2Span2Cap64p58_0_11_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p58_0_12_valid,⟨leaf_Hlawka330_advB2Span2Cap64p58_0_13_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_0_14_valid,leaf_Hlawka330_advB2Span2Cap64p58_0_15_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_0_16_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p58_0.orders model_Hlawka330_advB2Span2Cap64p58_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p58_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p58_0.orders model_Hlawka330_advB2Span2Cap64p58_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p58_0.orders model_Hlawka330_advB2Span2Cap64p58_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p58_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_13_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_14_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p58_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p58_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p58_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p58_0.signs i (model_Hlawka330_advB2Span2Cap64p58_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p58_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p58_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p58_0 valid_Hlawka330_advB2Span2Cap64p58_0
private def model_Hlawka330_advB2Span2Cap64p58_1 : ChartReplay 128 63 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 18270061027577074769099600787004106039357998468865011418979685528736443029418901323135997775581810688586152778960602128375125600321639714678654553107884815221516067443612873844174235658399115753324187964459360965153991143836757900912638350376609680930526261088679116424381661846504936267455517266713130386270494646881545450589656357754865515875951175289901001838058612414444679529473533964909573250607397974365535662280358378613497012205360706311295802791589215359987821151366752071937923546944468250855540225001088879332742647545640333052126192662794104494300769841833522733505796522194774175872467600042421406069360305102418439408198966756906330238831258737974076368994169308616229083422235470985109525311746513803087134850810268998125820773048794207976743377042326519642133341483229313316493013036297539497458030549191822939313382580080753881203242861481543967706787610820509691630214246704082801795437660251058365527030239158041960173413175061943684234886483638989020409016970535290506640359052974155795647736038335099709146097306321484533652867247703973405614077411425984400842462659311564252537752399170714281672894774585717782564035693582586327138585404231854128114256072776465559332720498736262145862246170353950654565003797942531130043291242533632784950433692135936195029036221792289165755093960392757363202993707537430300228787738903817808147235517292224312661343036216203993372338895419366654922818058960281969871223644148175229586856021715587350091121575873735417324902857781547032988024581443640308053737712364643369924046154035597830970313000795778411910728513416566777937983849121338055824871208528648839497098671211 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p58_0_1,cap_Hlawka330_advB2Span2Cap64p58_0_2,cap_Hlawka330_advB2Span2Cap64p58_0_3,cap_Hlawka330_advB2Span2Cap64p58_0_6,cap_Hlawka330_advB2Span2Cap64p58_0_7,cap_Hlawka330_advB2Span2Cap64p58_0_8,cap_Hlawka330_advB2Span2Cap64p58_0_9,cap_Hlawka330_advB2Span2Cap64p58_0_11,cap_Hlawka330_advB2Span2Cap64p58_0_12,cap_Hlawka330_advB2Span2Cap64p58_0_10,cap_Hlawka330_advB2Span2Cap64p58_0_13]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p58_1_0 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3832007901125070339108100604227017592631338918999404807752192801254489905791158304974444519723647164403468733985185735745333842232157775251349597612205012874532575939614778477822820825064754801163757116284373743079947913962896418355426841144525056 (-220679045820302469/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_1 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3793508166276985670385969960395095711154237358287101005228461759560895677686996769312075245974793827569437399187637311833972349981741931192333750461599730766189499916084981640279215507589286606198241077665889227600944951618766061025025267677036674 (-109230954414051051/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_2 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3728539617902927237255789108903947532027982268409126673587588240501648953376187760636634988857027402331412923106826742499422944170738961635174667321006071324104013964268059613098259750695229551291610854596043098221406278737490478325703120797499648 (-214720480105833111/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_3 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3810977348260807409865252677809735824809324887203121563179547888215353280595075441754788899237600330541833323765681730328267074929374538334724487008000660545897274235702030448433998846011939677994742770353994597038036128948891717214505316885397760 (-219467930731183491/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_4 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3784537707297977517653187254925524353178911464247245035112410532903813764208473617650633979866226616181488059818077315834356832396628830605586285339981660810240911121632391767943356117708783282733835932614674155238129749361105160204758424921506048 (-217945315201932147/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_5 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3512783091649135328499524703581316219713782153536902602812208451995853989402654402350684440196795696851633341143248381892594010993425591745545792115160189281724400744187228699284599176298381105041458530466085193713227854747292457735052242414104706 (-40459082796443121/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_6 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3709146297004317290826668928981290269654376067573954895026540907660285389700217405417783027649152464900720818724670472201900411649147906796873434179694782027934945118482759226619361047917286840512408883932717829500881905053853591255175650264678661 (-106801825755930087/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_7 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3642021505509957629444693452443150782398516301269354517173782482517206533111992334394074444380274510035716775231635349308096107189331224906066225132011464916745855005355612659668799567333739221300448076167753907538175051037582182152194033954275589 (-2621725533864044553/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_8 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3820868383935523095495846429707654806040070923535081154406290028107158434650017190142376732747513383714216649583693180402853125100398973639431031604186545171470424925730095395093584628052815816316059873238517494804689496282970069382988801244594437 (-55009385105015559/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_9 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3824064316368725781838371707275488452900370870076125331898274051128756520631384723166916133721733521150658399944934685080270065826529189847745116014026118420888598448444591472247690898041892826847864828897165915941981616189415838594577535732408448 (-220221591065295441/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_1_10 : ReplayLeaf 63 11 := (decodeReplayLeaf 16 3830993190819360769001185340192849203932340705843810308440991997303108997745944832339027353539663506976082740718961460207825327208037775724064882972421177909896941940204638597979901312104760801689793940685130606879104514485529937066202405651673222 (-220620618246462309/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p58_1 : ChartTree 63 11 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.split 2 true
                (.split 2 false
                  (.split 1 true
                    (.split 1 false
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_0)
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_1))
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_2))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_3))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_4))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_5))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_6))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_7))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_8))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_9))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_1_10)

private theorem support_Hlawka330_advB2Span2Cap64p58_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p58_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_0.Valid model_Hlawka330_advB2Span2Cap64p58_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p58_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_1.Valid model_Hlawka330_advB2Span2Cap64p58_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_2.Valid model_Hlawka330_advB2Span2Cap64p58_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_3.Valid model_Hlawka330_advB2Span2Cap64p58_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p58_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_4.Valid model_Hlawka330_advB2Span2Cap64p58_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_5.Valid model_Hlawka330_advB2Span2Cap64p58_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p58_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_6.Valid model_Hlawka330_advB2Span2Cap64p58_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_7.Valid model_Hlawka330_advB2Span2Cap64p58_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_8.Valid model_Hlawka330_advB2Span2Cap64p58_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p58_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_9_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_9.Valid model_Hlawka330_advB2Span2Cap64p58_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p58_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_1_10_valid : leaf_Hlawka330_advB2Span2Cap64p58_1_10.Valid model_Hlawka330_advB2Span2Cap64p58_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_1_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p58_1 : tree_Hlawka330_advB2Span2Cap64p58_1.Valid model_Hlawka330_advB2Span2Cap64p58_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p58_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_9_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_1_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p58_1.orders model_Hlawka330_advB2Span2Cap64p58_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p58_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p58_1.orders model_Hlawka330_advB2Span2Cap64p58_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p58_1.orders model_Hlawka330_advB2Span2Cap64p58_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p58_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_13_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p58_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p58_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p58_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p58_1.signs i (model_Hlawka330_advB2Span2Cap64p58_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p58_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p58_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p58_1 valid_Hlawka330_advB2Span2Cap64p58_1
private def model_Hlawka330_advB2Span2Cap64p58_2 : ChartReplay 128 21 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2432612500698753521207767241946189149540459783977964828899917925530850876144361483279548379690645663178999665741452113213076936913862040917565798037882858282793008028359150513594838068413267658100586614112201714987657108562394441383497323426493587598337576131784128306700963136085465510975549230126212926830286149315885779218756517237461812629413479802336945759421997806986486243103804796217786268678645429537460422811510358127452164755213157224542886316315824267754374841796568949740842874900163789798747291663701490032248492899740646087788704 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p58_0_1,cap_Hlawka330_advB2Span2Cap64p58_0_7,cap_Hlawka330_advB2Span2Cap64p58_0_8,cap_Hlawka330_advB2Span2Cap64p58_0_9,cap_Hlawka330_advB2Span2Cap64p58_0_12,cap_Hlawka330_advB2Span2Cap64p58_0_10,cap_Hlawka330_advB2Span2Cap64p58_0_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p58_2_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3827820778765193174260619614901756592886951434933871909839945479564304989196213179702919364288854736517169947512542580789529633420788114039227961924497305633689799434435567579539419258344454291207368079836166451326586242687907209394407283080233216 (-44087583187656777/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_2_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3367019045893675289032088504948055857824282436834679820520496237589605351155989821867301576441523410279305358079616855454917225311387088784593102221007204697379259649841018486250424744551192370842149665198137264729315210747863039642017743679103106 (-193901101291744629/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_2_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3683502077231922957777019303888694949883121243748641732996330842651737117772960400537525757574777704001994784113521289954047778395434474985804585091983218723260641646285199815493807749723743581169994683767730404555033925927866613514971932108718338 (-212126840870769447/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_2_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3527620491686479601202952304158991904796262483266987852641249690367083668419207757950722333770305711772807218957045703150000469192007859522883012129268600099010156797630430338861378525649844420620926564889624472283849718065010540588868642721194112 (-203149875146336979/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_2_4 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 3620854596959927928790907382815853195997457817958860324077577599438958982050509198179677259807620485025868125470063390519185938425026870599192576937684782877100134304134564774733327811800392462776269066644240209320612318009623712305439194794287238 (-521297686800618417849/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p58_2 : ChartTree 21 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_2_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_2_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_2_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_2_3))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_2_4)

private theorem support_Hlawka330_advB2Span2Cap64p58_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p58_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p58_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p58_2_0.Valid model_Hlawka330_advB2Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p58_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p58_2_1.Valid model_Hlawka330_advB2Span2Cap64p58_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p58_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p58_2_2.Valid model_Hlawka330_advB2Span2Cap64p58_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p58_2_3.Valid model_Hlawka330_advB2Span2Cap64p58_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p58_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p58_2_4.Valid model_Hlawka330_advB2Span2Cap64p58_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_2_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p58_2 : tree_Hlawka330_advB2Span2Cap64p58_2.Valid model_Hlawka330_advB2Span2Cap64p58_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p58_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_2_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_2_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_2_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p58_2.orders model_Hlawka330_advB2Span2Cap64p58_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p58_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p58_2.orders model_Hlawka330_advB2Span2Cap64p58_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p58_2.orders model_Hlawka330_advB2Span2Cap64p58_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p58_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_11_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p58_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p58_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p58_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p58_2.signs i (model_Hlawka330_advB2Span2Cap64p58_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p58_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p58_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p58_2 valid_Hlawka330_advB2Span2Cap64p58_2
private def model_Hlawka330_advB2Span2Cap64p58_3 : ChartReplay 128 24 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1086556785368246841879145038589436359499017439030408471065432293363131189034149468383454118080730203664399391982202054818320664069833306377602821645674639993358086658427040011956082433742604335345404491889417821673539954277997822394817054223348874459517892718665733288349812855848398060648628469074686228170347740153455711309487516308770817336765408835593368549608617217611783745631701605859712133837375267161446948360107642423617278156686117367470065347853312496413414047411359339690949804818986906850794881425423614926941897972487165099860728041084824151728532811903693845473354000039864049965096657771274834279410810056 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p58_0_1,cap_Hlawka330_advB2Span2Cap64p58_0_7,cap_Hlawka330_advB2Span2Cap64p58_0_12,cap_Hlawka330_advB2Span2Cap64p58_0_8,cap_Hlawka330_advB2Span2Cap64p58_0_9,cap_Hlawka330_advB2Span2Cap64p58_0_13,cap_Hlawka330_advB2Span2Cap64p58_0_10,cap_Hlawka330_advB2Span2Cap64p58_0_11]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p58_3_0 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3828156367429072983124490085084135817532986933405023686869648835191166704963947035528695664174338602017546237585342419068612739726028378966028059152960510949504281723167163938437735440319704695070809965996612838166271602089410737463691159710740736 (-2204572394263743983391/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_3_1 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3371194134571257022817731360891567666046180101293365360451899639575441678301314483338761228817272653522562275413157366869945777460703734804013917900808928431795729179710836606735465043667335752420732062590944230019127375050924582967056373095039106 (-6066923157023469/1562500000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_3_2 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3488405950900576745183173582654354444128025269509932588571412545139503197741802700519503247294676233202322364349018438712154057114854093655525379169638976035105602924859399975516895622208813165425057886176409104926134250373737221655281248349499520 (-40178315382867753/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_3_3 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3513180802244352890826664212387959142487478995894774699641505304501276327824103854977170615181458414357925622050817262753474486468402454447898522824195570008469432306797004221002348233924464940589740964596056764580732803091109847695228666650222720 (-8092732834230771/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_3_4 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3697143037523330009780191730839286061081165427174996877875284447704884804510653199108447317996427317116122435610647434333647511010582805056988008443885528860829026409500960823981539539065133386843210289203550955157748717381803542102547611960438918 (-212912399244477399/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_3_5 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3622911236614637895728809457446183141560565204638899809967792270916990067245176834074622264175721885385059587951539605227830619574443646068224753002110610978022916096994848660549004992118856618784304340693548438936553154973706273157933925441949824 (-20863751489161437/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_3_6 : ReplayLeaf 24 8 := (decodeReplayLeaf 16 3603408805120484282829597732279230758666495186325293571664168822424191328366295522200138369510288922276616269243621838738502504105132618471176602837960321513657678269106332522814849292139175102132582906421530163108921751956201039213736406368071814 (-41502880435305501/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p58_3 : ChartTree 24 8 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_0)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_1))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_2))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_3))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_4))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_5))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_3_6)

private theorem support_Hlawka330_advB2Span2Cap64p58_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p58_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_0.Valid model_Hlawka330_advB2Span2Cap64p58_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p58_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_1.Valid model_Hlawka330_advB2Span2Cap64p58_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p58_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_2_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_2.Valid model_Hlawka330_advB2Span2Cap64p58_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_3_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_3.Valid model_Hlawka330_advB2Span2Cap64p58_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p58_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_4_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_4.Valid model_Hlawka330_advB2Span2Cap64p58_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_5_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_5.Valid model_Hlawka330_advB2Span2Cap64p58_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p58_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_3_6_valid : leaf_Hlawka330_advB2Span2Cap64p58_3_6.Valid model_Hlawka330_advB2Span2Cap64p58_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_3_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p58_3 : tree_Hlawka330_advB2Span2Cap64p58_3.Valid model_Hlawka330_advB2Span2Cap64p58_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p58_3_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_3_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_3_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_3_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_3_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_3_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p58_3.orders model_Hlawka330_advB2Span2Cap64p58_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p58_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p58_3.orders model_Hlawka330_advB2Span2Cap64p58_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p58_3.orders model_Hlawka330_advB2Span2Cap64p58_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p58_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_12_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_13_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_10_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_11_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p58_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p58_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p58_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p58_3.signs i (model_Hlawka330_advB2Span2Cap64p58_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p58_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p58_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p58_3 valid_Hlawka330_advB2Span2Cap64p58_3
private def model_Hlawka330_advB2Span2Cap64p58_4 : ChartReplay 128 51 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 520800249628372254163059277712254639151488251231005191502641502288621029185300708472200662726120490745938800535342777400798870638312085264924987699202989781832334702253198416187057394531939754070487264175878117474145750471694040540414734345777314095492807774871250283157562296077213732693289642000499662258216558362861764463260386881269707594864966433651628200960805662801159563971955822264091278375683548680041075657689921942421315430137134714138542473153812896871504338964962516182539198179644385583350779471420355479131193239457854595383416686227779700987311691767605310161251436639916080786845301702925423004928578838091556635811721634002682332210982005832772788706052333012892998378382575110923324087303137141542303396657204584654091840439155713093439233413416950972415956140147428241162188368510247962025537726366933159917412992264868491751876952739484639306287583603542367137111031517089483288979686620206240382292824775890116084407043958983147942468728662417222325561946812394957419794087587145132110142726324527951741407597344161726233258903992386783043735223997847678581773085347433254597631502967548111902520765126943055209441446966181638247273925478591521525989113436593095966082770833467874509834592814201238853268681972223446676682641352600713734381100444686161849968049488037575574626347494926540326045780 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p58_0_1,cap_Hlawka330_advB2Span2Cap64p58_0_2,cap_Hlawka330_advB2Span2Cap64p58_0_3,cap_Hlawka330_advB2Span2Cap64p58_0_5,cap_Hlawka330_advB2Span2Cap64p58_0_6,cap_Hlawka330_advB2Span2Cap64p58_0_9,cap_Hlawka330_advB2Span2Cap64p58_0_11,cap_Hlawka330_advB2Span2Cap64p58_0_13,cap_Hlawka330_advB2Span2Cap64p58_0_10]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p58_4_0 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3829358850063089840393253317025934686068625010870332673214670606769213733906043926020143150128354328586980873563195585078132427893038084672144161886049195770194180018265991059061456848745151804884791929304908325534925089122402820709877589982605442 (-2205264928061434701747/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_1 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3793545908280552802815875790053115524745082178167221785967386109421793906861121644434066551742583289373584241906867998335526296428251637962885153875137753477514978751201819760060039964398747541291943627492299834707683636521998327673589466533367936 (-218464087268583081/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_2 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3806387488247955689303561057969543991568525712782019686777009176922804973014149455943307370083779869948697357749973910549242130374322040632317325678211921322493260621169250164815809114086022559169652928838835177300132439754962491059467643100807298 (-219203609567929533/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_3 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3750458761831166059340034688713447650734297938071768939197450518012031426239162883322231259424228901097240911525381773785030168295085389877986125230564586149514288567351289051293708248342739736971529357386912766335727079622261489359043156943704192 (-215982765056730021/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_4 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3779141851040551885968127566436729752345242255617746616664721694080447434938957555772624362509643401126761259402633837434984474284080383482089435359517223881185412828307039027341835880430226661880127714164408639217186459189426651093102942702362752 (-870538306519809/200000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_5 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3540696207520043080078680515759577481475462474887517816319257434845654604153953416506422951049795842075974151562136543793084134882891884768824768617878125073274716119766768631395795645763651011499737432547074670366075852382330500126169074253598848 (-203902886657127189/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_6 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3222222305028816574033118942654590041425457385846851818353080321192837856534512487703311860172731664145317378096302261694346687760007681618271061359640639967351624684554073976242404262079578266482674640695390963589220127672094224840131496747188354 (-37112498402858169/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_7 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3725227021264080354244175290561905584467566716740474152218277867392535405264187244305054881374184517900420254104746896665352045994568303041124127408140286460972857258786986450028987361192343511678385055747771828569413291744367644454892339570126976 (-214529715062787219/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_8 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3780490404865739320482402955704856767592145815369999164935422264409610084207480478623583942001313176610048100224274429695370034094368092038173370306286475980785703192338926591088410489388087833272492885773349419237798924283765630472582123456565376 (-217712238018668769/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_9 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3752083803832935025288962555257517176638419515537826965896210736105679107494489868849645673948516526888265817266176150296580884738795504439481617014814153838946212581790647947730349065004082944396236751504896893216449452630655513938038848655253634 (-2700954327365013/625000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p58_4_10 : ReplayLeaf 51 9 := (decodeReplayLeaf 16 3822499468825372259690511432788604244109920390123588092292282948993937439245146459015517436751716877495313604798641339783390956958121853143847408982664516996535030669088006140705778337645550929107819850487926773809044262233703592193314411628339330 (-220131472078558119/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p58_4 : ChartTree 51 9 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 1 false
                    (.split 2 false
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_0)
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_1))
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_2))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_3))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_4))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_5))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_6))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_7))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_8))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_9))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p58_4_10)

private theorem support_Hlawka330_advB2Span2Cap64p58_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p58_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_0.Valid model_Hlawka330_advB2Span2Cap64p58_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p58_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_1.Valid model_Hlawka330_advB2Span2Cap64p58_4 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p58_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_2.Valid model_Hlawka330_advB2Span2Cap64p58_4 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_3.Valid model_Hlawka330_advB2Span2Cap64p58_4 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_4.Valid model_Hlawka330_advB2Span2Cap64p58_4 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_5.Valid model_Hlawka330_advB2Span2Cap64p58_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p58_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_6_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_6.Valid model_Hlawka330_advB2Span2Cap64p58_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p58_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_7_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_7.Valid model_Hlawka330_advB2Span2Cap64p58_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p58_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_8_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_8.Valid model_Hlawka330_advB2Span2Cap64p58_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p58_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_9_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_9.Valid model_Hlawka330_advB2Span2Cap64p58_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p58_4_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p58_4_10_valid : leaf_Hlawka330_advB2Span2Cap64p58_4_10.Valid model_Hlawka330_advB2Span2Cap64p58_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p58_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p58_4_10 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p58_4 : tree_Hlawka330_advB2Span2Cap64p58_4.Valid model_Hlawka330_advB2Span2Cap64p58_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p58_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p58_4_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_9_valid⟩,leaf_Hlawka330_advB2Span2Cap64p58_4_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p58_4.orders model_Hlawka330_advB2Span2Cap64p58_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p58_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p58_4.orders model_Hlawka330_advB2Span2Cap64p58_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p58_4.orders model_Hlawka330_advB2Span2Cap64p58_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p58_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_11_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_13_valid
    · exact cap_Hlawka330_advB2Span2Cap64p58_0_10_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p58_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p58_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p58_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p58_4.signs i (model_Hlawka330_advB2Span2Cap64p58_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p58_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p58_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p58_4 valid_Hlawka330_advB2Span2Cap64p58_4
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
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p58_4 p ha hb X h

#print axioms solution
