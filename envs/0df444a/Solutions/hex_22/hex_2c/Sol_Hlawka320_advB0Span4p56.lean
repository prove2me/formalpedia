-- Prove2me | solution 1 for Hlawka320.advB0Span4p56
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:03:26.242135+00:00
-- url     : https://prove2.me/submissions/885d2b84-a173-4652-a1c7-7053a70635bc

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span4N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridAdverse375BLower320B0Span4N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span4N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span4N64 : supportGridAdverse375BLower320B0Span4N64.Valid (129/89:ℚ) (129/89:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span4p56_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_0_valid : cap_adv320B0Span4p56_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_1_valid : cap_adv320B0Span4p56_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_2_valid : cap_adv320B0Span4p56_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_3_valid : cap_adv320B0Span4p56_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_4_valid : cap_adv320B0Span4p56_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_5_valid : cap_adv320B0Span4p56_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_6_valid : cap_adv320B0Span4p56_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_7_valid : cap_adv320B0Span4p56_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_8_valid : cap_adv320B0Span4p56_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_9_valid : cap_adv320B0Span4p56_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_10_valid : cap_adv320B0Span4p56_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_0_11_valid : cap_adv320B0Span4p56_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p56_0 : ChartReplay 64 48 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 2496408477978665744645076622746388887699712317625777025858464758829813141645031518396989431194879740770646988551403307911358642762416384662395822148046470044174012929292948387505756414941143770883149719191003302816897251797915597859316435546880304305847723264937740841927162051054217932207196306333398475204536838559465678829349999185578790869518663619376083439196647354093021727621790349251211754341184626443674014238800005384204593478188025589311541188972713262744030560817710474167505503230242514135714775239108898264441903684553453463265408421377027805194398301377491007700978195437268665709832679793690185637202475960068926964368615392614631990271514064274643444891906051055535543907397697629695092770610824349275026085717462205833262098664718768824658670262948958154435630543474498595461501516083652544687811543889771662888826015794544165268557677315605092670496492391454642776636605049459736708466492307006112954921841077223548947172821799462370251372884287000944725899695093424813724476017683201678310168065841501659299125428472207833769348458301156596987187987885691347288967411717821280509182802724011848374797214858682771505274003723523976843485547032425108236764033340773320382618689550404042755750041469498607597657042114515387877 j.val
  caps := ![cap_adv320B0Span4p56_0_0,cap_adv320B0Span4p56_0_1,cap_adv320B0Span4p56_0_2,cap_adv320B0Span4p56_0_3,cap_adv320B0Span4p56_0_4,cap_adv320B0Span4p56_0_5,cap_adv320B0Span4p56_0_6,cap_adv320B0Span4p56_0_7,cap_adv320B0Span4p56_0_8,cap_adv320B0Span4p56_0_9,cap_adv320B0Span4p56_0_10,cap_adv320B0Span4p56_0_11]
  extra := asRow 0 0

private def leaf_adv320B0Span4p56_0_0 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3452518801410541884736548279862845109505205434757489927555653851031025960481467506856306559586506958360480992416955334740325502456656900088750097812725155240919451796270465932680950579666038208653327472354500660779714022546561034522399694771568896 (-248531116655746183317/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_1 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3385666929663165827505180456681530523908208672238354224837973203252165308770233768389820361728969235510791147416353736301904774483242548704849473600107314136891674110921131050462358508503891667981391064169032566558715189469161353156990666903244928 (-7799000180131863/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_2 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3369172059194485474455085253886780731106843388027229404376803633679115358766830780966167852860842828762932805486842626579573545066286185266531747381239365621130437112866237080642537743483660833130990761672289989907630211532919697218104998389842048 (-485062734929544597/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_3 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3125737178062300716128825835422757345510972645225571722189789959942448694669159489276492573217968564333107833512726172800568405452668731372208411780739879335406094783668565128321239919367589943532908716574451563903844599522981638110458974977867904 (-900030387845265381/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_4 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3216594631082122823486380759649983200234111200657828755160331920195518613224906681675512314183517547780723803753466481293682307222261374479783089965601342611404458762951131610571883752455594129359303125655073479711433904513084867459000207857561730 (-854202018536387047/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_5 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3253410405769661051283673143132009717585179092910514056235410579069137356970344949403939817965845521361368511228747870288548912661600466302075866156814060933266443553483685045031327729554339632014939299216286998176839879393131022426762038895509767 (-14637387798145135893/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_6 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3376265393969844546301474333101119692934148819513952556360959103436998814136242189967497397976731240025457830620736538242639569177585870149655508019924961752610170731421278037927471308952360599082367534652017989998049604485316025814791103131660418 (-1944335810211863553159/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_7 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3421849373214236375642112217488604224483573002057624515644825555695688273709052978737090305151684192875387926574552527683612591757209840213861307578750512656311193695289137754960560017470612920125282151464139551893893614959720111910110201557209218 (-492646726499705121/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_8 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3415850895152439280853344188008162835859921541264136897284996230414293720552172784204201255467651650294421027267651664082924776939949278559299231860566296351285374731141238743968659354083936597074241683104694320241836226659081073399612914210607367 (-122945783321574636567/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_0_9 : ReplayLeaf 48 12 := (decodeReplayLeaf 16 3430266517229973098376331574875952782720584807125895567675267128916269343993762121574896590275021225647343351940731808442501068995605049632922554812916665310825652022397828656562184469177976821237200218680084142084140020665566837265607749279142018 (-493858552181653063569/125000000000000000000:ℚ) true)

private def tree_adv320B0Span4p56_0 : ChartTree 48 12 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.leaf leaf_adv320B0Span4p56_0_0)
                  (.leaf leaf_adv320B0Span4p56_0_1))
                (.leaf leaf_adv320B0Span4p56_0_2))
              (.leaf leaf_adv320B0Span4p56_0_3))
            (.leaf leaf_adv320B0Span4p56_0_4))
          (.leaf leaf_adv320B0Span4p56_0_5))
        (.leaf leaf_adv320B0Span4p56_0_6))
      (.leaf leaf_adv320B0Span4p56_0_7))
    (.split 2 true
      (.leaf leaf_adv320B0Span4p56_0_8)
      (.leaf leaf_adv320B0Span4p56_0_9))

private theorem support_adv320B0Span4p56_0 : ∀ j, ((model_adv320B0Span4p56_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p56_0_0_valid : leaf_adv320B0Span4p56_0_0.Valid model_adv320B0Span4p56_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span4p56_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_1_valid : leaf_adv320B0Span4p56_0_1.Valid model_adv320B0Span4p56_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p56_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_2_valid : leaf_adv320B0Span4p56_0_2.Valid model_adv320B0Span4p56_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span4p56_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_3_valid : leaf_adv320B0Span4p56_0_3.Valid model_adv320B0Span4p56_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p56_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_4_valid : leaf_adv320B0Span4p56_0_4.Valid model_adv320B0Span4p56_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span4p56_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_5_valid : leaf_adv320B0Span4p56_0_5.Valid model_adv320B0Span4p56_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p56_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_6_valid : leaf_adv320B0Span4p56_0_6.Valid model_adv320B0Span4p56_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p56_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_7_valid : leaf_adv320B0Span4p56_0_7.Valid model_adv320B0Span4p56_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p56_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_8_valid : leaf_adv320B0Span4p56_0_8.Valid model_adv320B0Span4p56_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span4p56_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_0_9_valid : leaf_adv320B0Span4p56_0_9.Valid model_adv320B0Span4p56_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span4p56_0_9 (by decide +kernel)

private theorem valid_adv320B0Span4p56_0 : tree_adv320B0Span4p56_0.Valid model_adv320B0Span4p56_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p56_0_0_valid,leaf_adv320B0Span4p56_0_1_valid⟩,leaf_adv320B0Span4p56_0_2_valid⟩,leaf_adv320B0Span4p56_0_3_valid⟩,leaf_adv320B0Span4p56_0_4_valid⟩,leaf_adv320B0Span4p56_0_5_valid⟩,leaf_adv320B0Span4p56_0_6_valid⟩,leaf_adv320B0Span4p56_0_7_valid⟩,⟨leaf_adv320B0Span4p56_0_8_valid,leaf_adv320B0Span4p56_0_9_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span4p56_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p56_0.orders model_adv320B0Span4p56_0.signs := by
    simpa only [model_adv320B0Span4p56_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p56_0.orders model_adv320B0Span4p56_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p56_0.orders model_adv320B0Span4p56_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p56_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p56_0_0_valid
    · exact cap_adv320B0Span4p56_0_1_valid
    · exact cap_adv320B0Span4p56_0_2_valid
    · exact cap_adv320B0Span4p56_0_3_valid
    · exact cap_adv320B0Span4p56_0_4_valid
    · exact cap_adv320B0Span4p56_0_5_valid
    · exact cap_adv320B0Span4p56_0_6_valid
    · exact cap_adv320B0Span4p56_0_7_valid
    · exact cap_adv320B0Span4p56_0_8_valid
    · exact cap_adv320B0Span4p56_0_9_valid
    · exact cap_adv320B0Span4p56_0_10_valid
    · exact cap_adv320B0Span4p56_0_11_valid
  have hExtra : model_adv320B0Span4p56_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p56_0.extra.bound := by
    simp only [model_adv320B0Span4p56_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p56_0.signs i (model_adv320B0Span4p56_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p56_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p56_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p56_0 valid_adv320B0Span4p56_0
private def model_adv320B0Span4p56_1 : ChartReplay 64 24 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 1083563265614224416422363425141766883750640469043365184761999477108605501270322304038099376290121900567665794048695849183156252724950017718015797531427344975552436708306467552466007104340428746461931311876617301729937345222793573503863665717722271328979972545976290905835679918360890006649062824462325941446827803716906097555896036231053879205481282131285400227487099348840498117273322154559912571588741465210202620813258278446900501017379842118308391694513423525421557340191765069183388227275519130899927231557218213851918658082751421703328628999337507108536062425453573463882891525516800495483930285481012822379791422583 j.val
  caps := ![cap_adv320B0Span4p56_0_0,cap_adv320B0Span4p56_0_5,cap_adv320B0Span4p56_0_7,cap_adv320B0Span4p56_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span4p56_1_0 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3451415401303488352354060763418432353743945193806126353717971299368427168680992906214475524831461750426508625887911955262018938506888390967202896205358678798728038999266635381483496610332129949294173046337911982502809295140678701154081444127719554 (-496903371820293891/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_1_1 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3077189370590218242719193721061205640992364297637499836124467266171748284204877744532638331433234196969736053586500966667652397098429882731891231924415356145311254771461419621308284998454936906111842776938996190771143091793649729214124796011487360 (-7088411429937207/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_1_2 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3095391356941441138083723236109322596958988557925490728481099190815752329123466736477553613830766040719309436871140753801559929416574118407916901446235615210557268663151893677556151708399038685653874022462445903474784412681815152855669295394189442 (-427423055718898819/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_1_3 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3330191029148389665874348371407489798772672259155976515418752623671307198737514573612883985095850895274087871523025107392631912387867809509550739578577947269637261628153276948805887401381470794301850559667627228684908917544152283888893072780447872 (-239725293787399323/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_1_4 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3196721708036042387765866572971847837312244371082308909606876521138838992968176848489033117482533132621217622351315692620956603382767790752600590499750731055919637065972217305911313683861198839836819781317057720497208954773873531247034851326451842 (-920469790575693363/250000000000000000:ℚ) true)

private def tree_adv320B0Span4p56_1 : ChartTree 24 4 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 0 false
          (.leaf leaf_adv320B0Span4p56_1_0)
          (.leaf leaf_adv320B0Span4p56_1_1))
        (.leaf leaf_adv320B0Span4p56_1_2))
      (.leaf leaf_adv320B0Span4p56_1_3))
    (.leaf leaf_adv320B0Span4p56_1_4)

private theorem support_adv320B0Span4p56_1 : ∀ j, ((model_adv320B0Span4p56_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p56_1_0_valid : leaf_adv320B0Span4p56_1_0.Valid model_adv320B0Span4p56_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span4p56_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_1_1_valid : leaf_adv320B0Span4p56_1_1.Valid model_adv320B0Span4p56_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p56_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_1_2_valid : leaf_adv320B0Span4p56_1_2.Valid model_adv320B0Span4p56_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p56_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_1_3_valid : leaf_adv320B0Span4p56_1_3.Valid model_adv320B0Span4p56_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span4p56_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_1_4_valid : leaf_adv320B0Span4p56_1_4.Valid model_adv320B0Span4p56_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span4p56_1_4 (by decide +kernel)

private theorem valid_adv320B0Span4p56_1 : tree_adv320B0Span4p56_1.Valid model_adv320B0Span4p56_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span4p56_1_0_valid,leaf_adv320B0Span4p56_1_1_valid⟩,leaf_adv320B0Span4p56_1_2_valid⟩,leaf_adv320B0Span4p56_1_3_valid⟩,leaf_adv320B0Span4p56_1_4_valid⟩

theorem middlePrimal_replay_adv320B0Span4p56_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p56_1.orders model_adv320B0Span4p56_1.signs := by
    simpa only [model_adv320B0Span4p56_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p56_1.orders model_adv320B0Span4p56_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p56_1.orders model_adv320B0Span4p56_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p56_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p56_0_0_valid
    · exact cap_adv320B0Span4p56_0_5_valid
    · exact cap_adv320B0Span4p56_0_7_valid
    · exact cap_adv320B0Span4p56_0_6_valid
  have hExtra : model_adv320B0Span4p56_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p56_1.extra.bound := by
    simp only [model_adv320B0Span4p56_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p56_1.signs i (model_adv320B0Span4p56_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p56_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p56_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p56_1 valid_adv320B0Span4p56_1
private def cap_adv320B0Span4p56_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_2_1_valid : cap_adv320B0Span4p56_2_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_2_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p56_2_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p56_2_2_valid : cap_adv320B0Span4p56_2_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p56_2_2) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p56_2 : ChartReplay 64 53 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 6929888670043621605747093016467663051904284900952826618201258783183786544100688663523032066935763866280608246763859070721880869626009651719800099730349839417062341863555789889682862413147382192441859436282345199825827544898484017759742014950292714812763604805228093820061707864489002978178896589238216308492383326475210225853310749908066791426714816435787792801388515133506382605993351892333280448181278999912882468530317906853265336181676868636242305808720766986732013754860272544312398256200493087479836133316422039033707480995494270223800651885586939639792936796919742892401853074308878656201051755368087426040965211427447042109791701642352415050983871503119913570558563456220237993208429115070223677802300206734962078852519708626352052502815465672305019984625381613431817035439986988191440700860223881998226894005372196709564809435762053123787891836614017340421724978238692957306316775745402953233109082838060643373502100139903076470335937978064145447211750740353052826806154748219613599334205206316676467041857971194455012621076270449714087578401653797462358462122786089288739946273485478236605332069923456875061391547770727385000628825733502550023182548262284827991531221418300418688013364101098478311503169967905844771541565818465056057428487435385943705156733868788075663052497408942998047302119002409962892638448660941777734683222498275868194880473794767455570537 j.val
  caps := ![cap_adv320B0Span4p56_0_0,cap_adv320B0Span4p56_2_1,cap_adv320B0Span4p56_2_2,cap_adv320B0Span4p56_0_1,cap_adv320B0Span4p56_0_4,cap_adv320B0Span4p56_0_5,cap_adv320B0Span4p56_0_6,cap_adv320B0Span4p56_0_7,cap_adv320B0Span4p56_0_10]
  extra := asRow 0 0

private def leaf_adv320B0Span4p56_2_0 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3451516828054276541799907516521885659652728262258941619496517283595366534357166063497083521745093527911018588662010351601311107514605534267141670186348248405772413698847004405453505448860531381751217155680110148359827693227806139893107916955865218 (-993835950055293531/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_1 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3417499535674037528716788470222716935500655198101296245049442002427704772532211872557537276685229831597187720145614112177019668709978402006519222327533458308455160400013657280725546009284751813807906002270108744597476572800633595601676063575478402 (-984040971485580003/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_2 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3430763075929770904818134579232284800043112821723569416069443639395066832756412815667775386537238663439337983779614144192438983820291350798112721217586472347531811296267167971260867027742089668183484421642383726677954288723284212121068399493570816 (-197572015198130708061/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_3 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3361847401621555661380683551255739300808979473611963823405942429038763613643280872267072347814473490773722017935627861041110406047272049073594797950009268455767109182169238664825811223437996154322447452665060913592977095315512890777913840274808962 (-484008182668962377907/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_4 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3410243042920525217157641998061565633908367801155716797825116885654277954446767508121026101387560308707297024042161448770957546906893946629682291617955490208978345995344449460731605614361532779763752217853510160517535841047079009245986246379135106 (-122743938596580129183/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_5 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3107735700988829148478011502368519412298437777365881095721656709536233822424767657693787777643439549674618936811832445477677546877533314873244070529622934864209748920502999411271357164587870615781088685898929775479258888534845393122212488279756928 (-447423506938850697/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_6 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 2979787912577808422331286838520148704699529984707057376194421377953906344832061502072925507693751584221444657756141657675300607301090844886015263473671942105775287922667926099408471699548426211758104851346937723405555292105197026659134775306698882 (-134063358395397/39062500000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_7 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3363471792450040768803610951526556269726032701970017539764046515263770756051685110611001620139369561808254733907316640932887882149959998219630431677130863957556655138479723786006470664875678775757079997253428971935130649154681676623241362444017794 (-968484125661293349/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_8 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3400262562083454718896898849670940004199138672303667844007470174349886216478716170601854686220665905753946191716841536007231247044846906474065463430478972680703618393735335516813107773074976968221775351603283450359234776149344296024900402062360710 (-489538856186318571/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_9 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3352858709790582882582436647451987228527344014629166319648178943547515151305373637099928129090423392164943480682397722053875579902226532849255796936831489132414276140782701223969103168533028827903787550578675371724212756462282760756332176033513602 (-965428160284931583/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_2_10 : ReplayLeaf 53 9 := (decodeReplayLeaf 16 3443444597503853374147963021271981184943865605591152579945474119585463268257409348216564259324442145699809389465293867403653756173456264972870407133526005156764688585574115917631182207863165598433936514886710027708094858534446109599270835289108614 (-247877908260029277/62500000000000000:ℚ) true)

private def tree_adv320B0Span4p56_2 : ChartTree 53 9 :=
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
                      (.leaf leaf_adv320B0Span4p56_2_0)
                      (.leaf leaf_adv320B0Span4p56_2_1))
                    (.leaf leaf_adv320B0Span4p56_2_2))
                  (.leaf leaf_adv320B0Span4p56_2_3))
                (.leaf leaf_adv320B0Span4p56_2_4))
              (.leaf leaf_adv320B0Span4p56_2_5))
            (.leaf leaf_adv320B0Span4p56_2_6))
          (.leaf leaf_adv320B0Span4p56_2_7))
        (.leaf leaf_adv320B0Span4p56_2_8))
      (.leaf leaf_adv320B0Span4p56_2_9))
    (.leaf leaf_adv320B0Span4p56_2_10)

private theorem support_adv320B0Span4p56_2 : ∀ j, ((model_adv320B0Span4p56_2.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p56_2_0_valid : leaf_adv320B0Span4p56_2_0.Valid model_adv320B0Span4p56_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span4p56_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_1_valid : leaf_adv320B0Span4p56_2_1.Valid model_adv320B0Span4p56_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p56_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_2_valid : leaf_adv320B0Span4p56_2_2.Valid model_adv320B0Span4p56_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p56_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_3_valid : leaf_adv320B0Span4p56_2_3.Valid model_adv320B0Span4p56_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p56_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_4_valid : leaf_adv320B0Span4p56_2_4.Valid model_adv320B0Span4p56_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span4p56_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_5_valid : leaf_adv320B0Span4p56_2_5.Valid model_adv320B0Span4p56_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span4p56_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_6_valid : leaf_adv320B0Span4p56_2_6.Valid model_adv320B0Span4p56_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span4p56_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_7_valid : leaf_adv320B0Span4p56_2_7.Valid model_adv320B0Span4p56_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p56_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_8_valid : leaf_adv320B0Span4p56_2_8.Valid model_adv320B0Span4p56_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p56_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_9_valid : leaf_adv320B0Span4p56_2_9.Valid model_adv320B0Span4p56_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p56_2_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_2_10_valid : leaf_adv320B0Span4p56_2_10.Valid model_adv320B0Span4p56_2 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_2) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p56_2_10 (by decide +kernel)

private theorem valid_adv320B0Span4p56_2 : tree_adv320B0Span4p56_2.Valid model_adv320B0Span4p56_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p56_2_0_valid,leaf_adv320B0Span4p56_2_1_valid⟩,leaf_adv320B0Span4p56_2_2_valid⟩,leaf_adv320B0Span4p56_2_3_valid⟩,leaf_adv320B0Span4p56_2_4_valid⟩,leaf_adv320B0Span4p56_2_5_valid⟩,leaf_adv320B0Span4p56_2_6_valid⟩,leaf_adv320B0Span4p56_2_7_valid⟩,leaf_adv320B0Span4p56_2_8_valid⟩,leaf_adv320B0Span4p56_2_9_valid⟩,leaf_adv320B0Span4p56_2_10_valid⟩

theorem middlePrimal_replay_adv320B0Span4p56_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p56_2.orders model_adv320B0Span4p56_2.signs := by
    simpa only [model_adv320B0Span4p56_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p56_2.orders model_adv320B0Span4p56_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p56_2.orders model_adv320B0Span4p56_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p56_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p56_0_0_valid
    · exact cap_adv320B0Span4p56_2_1_valid
    · exact cap_adv320B0Span4p56_2_2_valid
    · exact cap_adv320B0Span4p56_0_1_valid
    · exact cap_adv320B0Span4p56_0_4_valid
    · exact cap_adv320B0Span4p56_0_5_valid
    · exact cap_adv320B0Span4p56_0_6_valid
    · exact cap_adv320B0Span4p56_0_7_valid
    · exact cap_adv320B0Span4p56_0_10_valid
  have hExtra : model_adv320B0Span4p56_2.extra.eval (chartPoint p X)≤model_adv320B0Span4p56_2.extra.bound := by
    simp only [model_adv320B0Span4p56_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p56_2.signs i (model_adv320B0Span4p56_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p56_2 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p56_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p56_2 valid_adv320B0Span4p56_2
private def model_adv320B0Span4p56_3 : ChartReplay 64 40 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 556609417331047642821676802378271037588186478293287315158240492154588702466972249615855862225686612900425898884908785154502066781047869583857632152941657242303277718782832512833772054864935543160173107578043244655969606223729819903335082797441390324971104758272707670980312429637723276275525902906218090788116823764759644430051853011065549855672456223761632428422602082979524746003646577837952824966532150578890583958290508705463992802929719319040690143052293823561349470442770375936687323233728466513915399179850606881784288347692923795381024023096713683967131807534443634372539126229522440254424858636314494732067553319968875956619310560822626714407536757979703081478580165454167865657096184474546594420090535621274519968123349506684263499769332418744109447997862086099658726647019428706443964056823518788981623453615113381744052695808809074341339356760192424075669019887371776376020746622871056734778354785396722085178270421070872792044272764041813302079948779668955586828567046486328996592653716864060246374410723351357877180592855 j.val
  caps := ![cap_adv320B0Span4p56_0_0,cap_adv320B0Span4p56_0_1,cap_adv320B0Span4p56_2_1,cap_adv320B0Span4p56_2_2,cap_adv320B0Span4p56_0_4,cap_adv320B0Span4p56_0_8,cap_adv320B0Span4p56_0_11,cap_adv320B0Span4p56_0_5,cap_adv320B0Span4p56_0_10,cap_adv320B0Span4p56_0_7,cap_adv320B0Span4p56_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span4p56_3_0 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3453388664730856015735727211663005546151616671888969126267603046174961129698973791253988751356121789474339436145823411327655195874090336921076838676738210190537475812618146707815568933451265478480300155037242588959684261018178422854891629535633538 (-19887498424217901/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_1 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3421585283376991094922473582589303161773867645549994891877989180822089690250528573647583164724125293276126576495701828231851565777644480137970247824849770834703664527618775051459970277895682514616679269008385663214914483198184079047978323477160064 (-19704348474634359/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_2 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3297268280918535526243057314199387254005267751396616822048471130844464663647046154592596427634223092760947750743017102349370165727263247992196833436597950520429854309185148483650817689783366237071631001292857089158884918120868612891661884513222784 (-474710677015266213/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_3 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3335505019900492927055418284769216704546769177470423322784078834779751636672466742534975222630687115585301765387791187294164542109324960584566792444436083355949257527116036955787001760195437264559322862843917472941168625767722376833183674534903938 (-960431315424191271/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_4 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 2820088315737051604674413580471587102826782371849028640801079735562900626931578885635828872778015572269023786746359704839602832986678042391546111429056676411620466279690743098924443681993945449486516289771967599774229463142740650578404349159936130 (-25375665523996779/7812500000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_5 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3066886871540517081501403460546276898815862064257358827249327048156620897918166272173489102942599938519352120091309971574681172443886217019734634739629510336414155047602681689325962040943890209562921002624116046195789626880186124652977049907028096 (-1766169841888850287617/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_6 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3343498406389633649755999910485241889376553409829892929788583349174666104791412518446632367267231306212310201222494964654891638187986891856824889395961219957396992322666112742959915688312225354545873721775888106568953649545538324937807235239358598 (-962732929329661467/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_7 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3391740709403577927141332466783833819361769147394883977625884065788247719117167476948238854398684739535322928685317105676173138673227666504950356186452359478557695195829281503010636750664542818459149991910830975321682045204666950870604344798208134 (-488311952970102129/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_8 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3188144557720849229690813044966207766945698601344157065129656961607836995404248407969859329074265952072459360923542064503589728955803407835909094909620701315692074793513883263658540263525836043811184843162959438773353808881265034487110307143135362 (-918000057740534517/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p56_3_9 : ReplayLeaf 40 11 := (decodeReplayLeaf 16 3285690524108546381748982862508683103748011154283887175582582476784956271503327975306686347452561391590500051702788742918548169104124576601704324610562440926171303046710436070063270371254977532030697217481616749589377825534554961374361484009054338 (-37843505504823111/10000000000000000:ℚ) true)

private def tree_adv320B0Span4p56_3 : ChartTree 40 11 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.leaf leaf_adv320B0Span4p56_3_0)
                    (.leaf leaf_adv320B0Span4p56_3_1))
                  (.leaf leaf_adv320B0Span4p56_3_2))
                (.leaf leaf_adv320B0Span4p56_3_3))
              (.leaf leaf_adv320B0Span4p56_3_4))
            (.leaf leaf_adv320B0Span4p56_3_5))
          (.leaf leaf_adv320B0Span4p56_3_6))
        (.leaf leaf_adv320B0Span4p56_3_7))
      (.leaf leaf_adv320B0Span4p56_3_8))
    (.leaf leaf_adv320B0Span4p56_3_9)

private theorem support_adv320B0Span4p56_3 : ∀ j, ((model_adv320B0Span4p56_3.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p56_3_0_valid : leaf_adv320B0Span4p56_3_0.Valid model_adv320B0Span4p56_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span4p56_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_1_valid : leaf_adv320B0Span4p56_3_1.Valid model_adv320B0Span4p56_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p56_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_2_valid : leaf_adv320B0Span4p56_3_2.Valid model_adv320B0Span4p56_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p56_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_3_valid : leaf_adv320B0Span4p56_3_3.Valid model_adv320B0Span4p56_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B0Span4p56_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_4_valid : leaf_adv320B0Span4p56_3_4.Valid model_adv320B0Span4p56_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span4p56_3_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_5_valid : leaf_adv320B0Span4p56_3_5.Valid model_adv320B0Span4p56_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span4p56_3_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_6_valid : leaf_adv320B0Span4p56_3_6.Valid model_adv320B0Span4p56_3 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span4p56_3_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_7_valid : leaf_adv320B0Span4p56_3_7.Valid model_adv320B0Span4p56_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span4p56_3_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_8_valid : leaf_adv320B0Span4p56_3_8.Valid model_adv320B0Span4p56_3 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span4p56_3_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p56_3_9_valid : leaf_adv320B0Span4p56_3_9.Valid model_adv320B0Span4p56_3 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p56_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p56_3_9 (by decide +kernel)

private theorem valid_adv320B0Span4p56_3 : tree_adv320B0Span4p56_3.Valid model_adv320B0Span4p56_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p56_3_0_valid,leaf_adv320B0Span4p56_3_1_valid⟩,leaf_adv320B0Span4p56_3_2_valid⟩,leaf_adv320B0Span4p56_3_3_valid⟩,leaf_adv320B0Span4p56_3_4_valid⟩,leaf_adv320B0Span4p56_3_5_valid⟩,leaf_adv320B0Span4p56_3_6_valid⟩,leaf_adv320B0Span4p56_3_7_valid⟩,leaf_adv320B0Span4p56_3_8_valid⟩,leaf_adv320B0Span4p56_3_9_valid⟩

theorem middlePrimal_replay_adv320B0Span4p56_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p56_3.orders model_adv320B0Span4p56_3.signs := by
    simpa only [model_adv320B0Span4p56_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p56_3.orders model_adv320B0Span4p56_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p56_3.orders model_adv320B0Span4p56_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p56_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p56_0_0_valid
    · exact cap_adv320B0Span4p56_0_1_valid
    · exact cap_adv320B0Span4p56_2_1_valid
    · exact cap_adv320B0Span4p56_2_2_valid
    · exact cap_adv320B0Span4p56_0_4_valid
    · exact cap_adv320B0Span4p56_0_8_valid
    · exact cap_adv320B0Span4p56_0_11_valid
    · exact cap_adv320B0Span4p56_0_5_valid
    · exact cap_adv320B0Span4p56_0_10_valid
    · exact cap_adv320B0Span4p56_0_7_valid
    · exact cap_adv320B0Span4p56_0_6_valid
  have hExtra : model_adv320B0Span4p56_3.extra.eval (chartPoint p X)≤model_adv320B0Span4p56_3.extra.bound := by
    simp only [model_adv320B0Span4p56_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p56_3.signs i (model_adv320B0Span4p56_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p56_3 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p56_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p56_3 valid_adv320B0Span4p56_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,true,false]],![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p56_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p56_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p56_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p56_3 p ha hb X h

#print axioms solution
