-- Prove2me | solution 1 for Hlawka330.advB3Span2p83
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:09:38.097554+00:00
-- url     : https://prove2.me/submissions/dac56509-5078-44b8-bc71-8adde163eca1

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
private def cap_adv330B3Span2p83_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_0_0_valid : cap_adv330B3Span2p83_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_0_1_valid : cap_adv330B3Span2p83_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_0_2_valid : cap_adv330B3Span2p83_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_0_3_valid : cap_adv330B3Span2p83_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_0_4_valid : cap_adv330B3Span2p83_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p83_0 : ChartReplay 64 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 4158049863843481330867676547728141418948270900091220981797037203939545919227988631558734113751781827513321666229323841812836923162156452161736730223370373348841711499014049906230147393529713545146488859231263321624164423378310406571021115175963147812511658152061674865400924175115780615706357065540160194080938824429878264390404360263324853981675719823312745165388621865238464193225774439404076476101249385124846434071210776232903044219292124765212360982359217119538342524573040878411882042703215305928876292211338910607529720281313619554434276637737863046549944743480803313556973357377021081631748964723188870545932435009008085838076436341956097274333311901676033959178624211619011517941104655897429330025187638398277638315162496786589744120595203950679606000525509437017646933012043190779368327064550 j.val
  caps := ![cap_adv330B3Span2p83_0_0,cap_adv330B3Span2p83_0_1,cap_adv330B3Span2p83_0_2,cap_adv330B3Span2p83_0_3,cap_adv330B3Span2p83_0_4]
  extra := asRow 0 0

private def leaf_adv330B3Span2p83_0_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3927429844446582036885349611588235501964151469356487463060722446646644478530458327982355761774223153759394015235558865113072471182749940495814690965244761681946442311829908551984968252632055119778582142708846307326486004974841261511622731069427842 (-452348479108812760233/100000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_0_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3642728757837676690732426649903679247785311129577987272650402055010517572791017761525180308865445186098205417226830213759291715911955604359030346534810819404442721304097137430740120231638291050356629061630648297299915225666238729659757885096128640 (-1048893858701447421/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_0_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3262294154514110621804138878483830170659423695389456653893670372277951398159876790638505485840406674261974542865021511823795028953159941876714055371599798329763233268254457485793725026920660749324684962626365131745336008805606931134571879515480194 (-1878701710570282947/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_0_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3796664819937669533297933747053472648292632704494977617022893852633324539310520956796039925027807666848135989498823664914978957685770023766439307751502920381934149797510861655452351037323063866391623345619281000477745635483378023757842257600700546 (-2186436996567996891/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_0_4 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3903045410557236547762248627208036631993033606590537496741264603257378066818166546787962647218457001414329968858143183496767621717273809141699703787101224494911985919305345941517832320399911953301631449982159328912914636175233464147637659084718210 (-561924953599799918973/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_0_5 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3681312520086388419126175904086392830665757233470720610390440442103854287161164034542394186960789488056560838559198365887335349011605199067970745565335962553564074020724904713451489025715193585434735586509383925561745396056400402065241407285829762 (-212000746591200639/50000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_0_6 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3710005637364355573148904128344965071249790530687054923300303862741325976914241631662767024472829048206470558909481755420723610382632895506810927612542428535828436613814016925384994297705444737428356730041340577392989344723369512925867359290830978 (-1082745833363866791/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p83_0 : ChartTree 31 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B3Span2p83_0_0)
              (.leaf leaf_adv330B3Span2p83_0_1))
            (.leaf leaf_adv330B3Span2p83_0_2))
          (.leaf leaf_adv330B3Span2p83_0_3))
        (.leaf leaf_adv330B3Span2p83_0_4))
      (.leaf leaf_adv330B3Span2p83_0_5))
    (.leaf leaf_adv330B3Span2p83_0_6)

private theorem support_adv330B3Span2p83_0 : ∀ j, ((model_adv330B3Span2p83_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p83_0_0_valid : leaf_adv330B3Span2p83_0_0.Valid model_adv330B3Span2p83_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_adv330B3Span2p83_0_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_0_1_valid : leaf_adv330B3Span2p83_0_1.Valid model_adv330B3Span2p83_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B3Span2p83_0_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_0_2_valid : leaf_adv330B3Span2p83_0_2.Valid model_adv330B3Span2p83_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B3Span2p83_0_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_0_3_valid : leaf_adv330B3Span2p83_0_3.Valid model_adv330B3Span2p83_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B3Span2p83_0_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_0_4_valid : leaf_adv330B3Span2p83_0_4.Valid model_adv330B3Span2p83_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B3Span2p83_0_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_0_5_valid : leaf_adv330B3Span2p83_0_5.Valid model_adv330B3Span2p83_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv330B3Span2p83_0_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_0_6_valid : leaf_adv330B3Span2p83_0_6.Valid model_adv330B3Span2p83_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B3Span2p83_0_6 (by decide +kernel)

private theorem valid_adv330B3Span2p83_0 : tree_adv330B3Span2p83_0.Valid model_adv330B3Span2p83_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv330B3Span2p83_0_0_valid,leaf_adv330B3Span2p83_0_1_valid⟩,leaf_adv330B3Span2p83_0_2_valid⟩,leaf_adv330B3Span2p83_0_3_valid⟩,leaf_adv330B3Span2p83_0_4_valid⟩,leaf_adv330B3Span2p83_0_5_valid⟩,leaf_adv330B3Span2p83_0_6_valid⟩

theorem middlePrimal_replay_adv330B3Span2p83_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p83_0.orders model_adv330B3Span2p83_0.signs := by
    simpa only [model_adv330B3Span2p83_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p83_0.orders model_adv330B3Span2p83_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p83_0.orders model_adv330B3Span2p83_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p83_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p83_0_0_valid
    · exact cap_adv330B3Span2p83_0_1_valid
    · exact cap_adv330B3Span2p83_0_2_valid
    · exact cap_adv330B3Span2p83_0_3_valid
    · exact cap_adv330B3Span2p83_0_4_valid
  have hExtra : model_adv330B3Span2p83_0.extra.eval (chartPoint p X)≤model_adv330B3Span2p83_0.extra.bound := by
    simp only [model_adv330B3Span2p83_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p83_0.signs i (model_adv330B3Span2p83_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p83_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p83_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p83_0 valid_adv330B3Span2p83_0
private def cap_adv330B3Span2p83_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_1_valid : cap_adv330B3Span2p83_1_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(481123/50000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_2_valid : cap_adv330B3Span2p83_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(9313609/100000000:ℚ),(481123/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_3_valid : cap_adv330B3Span2p83_1_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_3) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_4_valid : cap_adv330B3Span2p83_1_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_5_valid : cap_adv330B3Span2p83_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(9313609/100000000:ℚ),(5111709/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_6_valid : cap_adv330B3Span2p83_1_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_6) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_11_valid : cap_adv330B3Span2p83_1_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_11) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_1_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_1_12_valid : cap_adv330B3Span2p83_1_12.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_1_12) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p83_1 : ChartReplay 64 59 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 940248844801910596348341077002989061717533649132520621319295545351585163828561313254668743080733579721488280005184428237583109038166466234385336379172279282086163627776566234197144045386213490007855778985251244712393254092541879166833520724166182200749263271170156402375745731578277900146300185496427621906795662915272176664741740275713862993064158850208136426000846770341639416534793190070121686412604166740955302477437680896717071692310064459518679196133469977943216332245527141061581393148143232094207035011003637965238274957502310969582317230666171100962773712246914900225953958172927583144026620732345680861820758179512665094142824851432014223444921001481522027449914895183534559660247782794418574246014039234899427506530647623541187815770029374810342862703282996954110603381137463868726688812601053399217621910035367632245702238479016514536759657090223500371743221957283231895042405601432480639617301202659902535918794551338194860473996796788454267173707487899816471477734609631501433832442807417864188346739421654197438542988657501668109093702708779589581680357145829415737482336195258596627656080958386547885947537051490350089455649438524902102871770113081244044054780609209299623169549434197901447321700159638290303992927790837306536889933756179818041759295244520197406800326909898543850490946399242985341772960085853046451064314040121549743278004631730069417476326706386183686193388104179767225137887410993743908583651132154565524966502557156822789891147169183360965242654564643566311055796568956205530030823527862184 j.val
  caps := ![cap_adv330B3Span2p83_0_0,cap_adv330B3Span2p83_1_1,cap_adv330B3Span2p83_1_2,cap_adv330B3Span2p83_1_3,cap_adv330B3Span2p83_1_4,cap_adv330B3Span2p83_1_5,cap_adv330B3Span2p83_1_6,cap_adv330B3Span2p83_0_1,cap_adv330B3Span2p83_0_2,cap_adv330B3Span2p83_0_3,cap_adv330B3Span2p83_0_4,cap_adv330B3Span2p83_1_11,cap_adv330B3Span2p83_1_12]
  extra := asRow 0 0

private def leaf_adv330B3Span2p83_1_0 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3927936431214961225308320487713745888456625546244830996222369865489045493994417663363842617702135964635109742005583337354189049367461993847674248252215657919788049964084335036823761324172766210385604363124833521066266216696352627775481679807774850 (-1131017075925642069/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_1 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3883465281066781564900467606696446679756785546528766345355088958925345474515903430240245894570893252505092645866418156706316671834359105536693038189111096451663035563304201812337111934419922033960113464023733951364800523328347888120239916384608384 (-559105978524042601983/125000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_2 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3914908876157516627864870813999128386978540659424802160606646264877758241101251024402278027627825153531039301862840012076742732857774129572910040100651115435930243230191918961641928271693562041432584579062462983978119650819708987113836546334478464 (-45090636046953627/10000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_3 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3810340813351781375371525833735616110387549470386493154081321181125099464014106919399481692563553166245877190393507216007036831763612761992234209765503174336042088187695734417784224350238654810712866771060326686296647974489895151030990012837163136 (-21943127571588921/5000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_4 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3910099622841665011235061167720102770090155264631647690094822104906298770905852106346307084251894898991850544507414426168503564191407363201471221310770464668683302499530102314990936441764359621092479511934833298968919737048177997686108200240746624 (-281470274824179957/62500000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_5 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3622627272968750376418050525193255067043731637434691242740272036802610450560061718038454954134702653325655188568029493806805565096485592919034235281940761906344295460057468155935475060073233991387886735232736389536896622350564000347537136236744832 (-1043105812182242343/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_6 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3225284564610185522307727249049780858611556682040235535313464805153102694669307304124094400009298007611119067326553504426206009455249177906236716216752078336829217821508654713504957979960287609063268295525022903476009541624870687587308372336701570 (-928694231048825667/250000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_7 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3903029964726928868345687020128614529842971851309227620096934135511979146900483348247910937874482284081171312599064635098356379141541407823077099503906267930879397489085964365277923112407330830339693305254237081736591747387504194958761357761962114 (-224769088908768381/50000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_8 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3868889079657299725152285407623667981186169001644798098100867087570564509675257162841604846334446892631829232680480561722420550191555714545364112126033748568520159416776848431382399052641710544106071288344363536071271986208676751968433513163640962 (-2228029713037421919/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_9 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3903505816116281501208032162251982846365011680623164817009839508215717288541483342906046152065363641366708262329925737114723876596370880008443544441615166209302664066040321825933124121745651084291547135818232240502281309655155974170702993455407234 (-22479649880310057/5000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_10 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 2829586719968169268760027413960164332616849805975255471091221230271163688722406099682929246938696225872205631338762832151616461251504719130693441262278157841356686677570387900190694418703694314441732947847585110069091598453288125591310470972424322 (-112916133443681271069/25000000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_1_11 : ReplayLeaf 59 13 := (decodeReplayLeaf 16 3855995249545551644123406390055568160624377693230781536599305319207178983009064622766214451791412541970327810644464694497355096068621219936251563410549738094804199093060823091114052398621927030487631834780241305769002804085944670669361660362223746 (-1110302186726220729/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p83_1 : ChartTree 59 13 :=
  .split 1 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.split 2 true
                      (.leaf leaf_adv330B3Span2p83_1_0)
                      (.leaf leaf_adv330B3Span2p83_1_1))
                    (.leaf leaf_adv330B3Span2p83_1_2))
                  (.leaf leaf_adv330B3Span2p83_1_3))
                (.leaf leaf_adv330B3Span2p83_1_4))
              (.leaf leaf_adv330B3Span2p83_1_5))
            (.leaf leaf_adv330B3Span2p83_1_6))
          (.leaf leaf_adv330B3Span2p83_1_7))
        (.leaf leaf_adv330B3Span2p83_1_8))
      (.split 1 false
        (.leaf leaf_adv330B3Span2p83_1_9)
        (.leaf leaf_adv330B3Span2p83_1_10)))
    (.leaf leaf_adv330B3Span2p83_1_11)

private theorem support_adv330B3Span2p83_1 : ∀ j, ((model_adv330B3Span2p83_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p83_1_0_valid : leaf_adv330B3Span2p83_1_0.Valid model_adv330B3Span2p83_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false) leaf_adv330B3Span2p83_1_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_1_valid : leaf_adv330B3Span2p83_1_1.Valid model_adv330B3Span2p83_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B3Span2p83_1_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_2_valid : leaf_adv330B3Span2p83_1_2.Valid model_adv330B3Span2p83_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B3Span2p83_1_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_3_valid : leaf_adv330B3Span2p83_1_3.Valid model_adv330B3Span2p83_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B3Span2p83_1_3 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_4_valid : leaf_adv330B3Span2p83_1_4.Valid model_adv330B3Span2p83_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv330B3Span2p83_1_4 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_5_valid : leaf_adv330B3Span2p83_1_5.Valid model_adv330B3Span2p83_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B3Span2p83_1_5 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_6_valid : leaf_adv330B3Span2p83_1_6.Valid model_adv330B3Span2p83_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv330B3Span2p83_1_6 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_7_valid : leaf_adv330B3Span2p83_1_7.Valid model_adv330B3Span2p83_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv330B3Span2p83_1_7 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_8_valid : leaf_adv330B3Span2p83_1_8.Valid model_adv330B3Span2p83_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv330B3Span2p83_1_8 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_9_valid : leaf_adv330B3Span2p83_1_9.Valid model_adv330B3Span2p83_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv330B3Span2p83_1_9 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_10_valid : leaf_adv330B3Span2p83_1_10.Valid model_adv330B3Span2p83_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv330B3Span2p83_1_10 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_1_11_valid : leaf_adv330B3Span2p83_1_11.Valid model_adv330B3Span2p83_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B3Span2p83_1_11 (by decide +kernel)

private theorem valid_adv330B3Span2p83_1 : tree_adv330B3Span2p83_1.Valid model_adv330B3Span2p83_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B3Span2p83_1_0_valid,leaf_adv330B3Span2p83_1_1_valid⟩,leaf_adv330B3Span2p83_1_2_valid⟩,leaf_adv330B3Span2p83_1_3_valid⟩,leaf_adv330B3Span2p83_1_4_valid⟩,leaf_adv330B3Span2p83_1_5_valid⟩,leaf_adv330B3Span2p83_1_6_valid⟩,leaf_adv330B3Span2p83_1_7_valid⟩,leaf_adv330B3Span2p83_1_8_valid⟩,⟨leaf_adv330B3Span2p83_1_9_valid,leaf_adv330B3Span2p83_1_10_valid⟩⟩,leaf_adv330B3Span2p83_1_11_valid⟩

theorem middlePrimal_replay_adv330B3Span2p83_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p83_1.orders model_adv330B3Span2p83_1.signs := by
    simpa only [model_adv330B3Span2p83_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p83_1.orders model_adv330B3Span2p83_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p83_1.orders model_adv330B3Span2p83_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p83_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p83_0_0_valid
    · exact cap_adv330B3Span2p83_1_1_valid
    · exact cap_adv330B3Span2p83_1_2_valid
    · exact cap_adv330B3Span2p83_1_3_valid
    · exact cap_adv330B3Span2p83_1_4_valid
    · exact cap_adv330B3Span2p83_1_5_valid
    · exact cap_adv330B3Span2p83_1_6_valid
    · exact cap_adv330B3Span2p83_0_1_valid
    · exact cap_adv330B3Span2p83_0_2_valid
    · exact cap_adv330B3Span2p83_0_3_valid
    · exact cap_adv330B3Span2p83_0_4_valid
    · exact cap_adv330B3Span2p83_1_11_valid
    · exact cap_adv330B3Span2p83_1_12_valid
  have hExtra : model_adv330B3Span2p83_1.extra.eval (chartPoint p X)≤model_adv330B3Span2p83_1.extra.bound := by
    simp only [model_adv330B3Span2p83_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p83_1.signs i (model_adv330B3Span2p83_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p83_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p83_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p83_1 valid_adv330B3Span2p83_1
private def model_adv330B3Span2p83_2 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2576089833340718765888746232388730819029651095741509894789265957207354296122721471799158498724877277500557307187282111786891376061913771982534157934435537742350097172074867471748391613397062829423362218043413698298369506649848979314746456085092005983461566711215444208200734214385831046892963714695621914531412192785034039953301342391957427119647847931469286175064853057876902123097977693715723329962028688337673225457040895614605597084955438916213012038251527551067 j.val
  caps := ![cap_adv330B3Span2p83_0_3,cap_adv330B3Span2p83_0_0,cap_adv330B3Span2p83_0_1,cap_adv330B3Span2p83_0_2]
  extra := asRow 0 0

private def leaf_adv330B3Span2p83_2_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3924826141092130372685111881572481559809773720830268733802945337620732963835923638030344905651373697966801362201407220936368079748091611465832543361111089019788962261172612404835329184058913063611139243847371888665776206413443437978296557598224514 (-226024295075275413/50000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_2_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3772200995001482844423978186493887305447665896972825735091801515941352170856851826809937118409068467398894340994161788960060447570177336971785230689620473885370896186798333995174617482350527488262146599189982108107405032299160501991468324972732546 (-2172348645025259181/500000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_2_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3631713849167844155463372558418783666241680346295347490856403544530798480561429912286225514529590709008523478122924425586675422951099330400803340191336504328921472814295986096847442549617286939739330331409094705397461980699519719226741394427568258 (-1045722214030355443359/250000000000000000000:ℚ) true)

private def tree_adv330B3Span2p83_2 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv330B3Span2p83_2_0)
      (.leaf leaf_adv330B3Span2p83_2_1))
    (.leaf leaf_adv330B3Span2p83_2_2)

private theorem support_adv330B3Span2p83_2 : ∀ j, ((model_adv330B3Span2p83_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p83_2_0_valid : leaf_adv330B3Span2p83_2_0.Valid model_adv330B3Span2p83_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv330B3Span2p83_2_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_2_1_valid : leaf_adv330B3Span2p83_2_1.Valid model_adv330B3Span2p83_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B3Span2p83_2_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_2_2_valid : leaf_adv330B3Span2p83_2_2.Valid model_adv330B3Span2p83_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B3Span2p83_2_2 (by decide +kernel)

private theorem valid_adv330B3Span2p83_2 : tree_adv330B3Span2p83_2.Valid model_adv330B3Span2p83_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B3Span2p83_2_0_valid,leaf_adv330B3Span2p83_2_1_valid⟩,leaf_adv330B3Span2p83_2_2_valid⟩

theorem middlePrimal_replay_adv330B3Span2p83_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p83_2.orders model_adv330B3Span2p83_2.signs := by
    simpa only [model_adv330B3Span2p83_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p83_2.orders model_adv330B3Span2p83_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p83_2.orders model_adv330B3Span2p83_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p83_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p83_0_3_valid
    · exact cap_adv330B3Span2p83_0_0_valid
    · exact cap_adv330B3Span2p83_0_1_valid
    · exact cap_adv330B3Span2p83_0_2_valid
  have hExtra : model_adv330B3Span2p83_2.extra.eval (chartPoint p X)≤model_adv330B3Span2p83_2.extra.bound := by
    simp only [model_adv330B3Span2p83_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p83_2.signs i (model_adv330B3Span2p83_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p83_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p83_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p83_2 valid_adv330B3Span2p83_2
private def cap_adv330B3Span2p83_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_3_0_valid : cap_adv330B3Span2p83_3_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_3_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B3Span2p83_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_adv330B3Span2p83_3_3_valid : cap_adv330B3Span2p83_3_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B3Span2p83_3_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B3Span2p83_3 : ChartReplay 64 21 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1912121804140126627615852028427475389028755648218196634508602750991307411245766638361056021193388276322258655431694191808104727349501014122516028136306804636596850220753089905702819150241286084106589601556949458166724200963080538451294153125292532552723754309490620644671429071647074947377913976820914757635819343449136936496064679806446391815168661638015615141926379456252748379258040660484450430522384098975255581149132400061690551864156971485846847910733036243893383070010524594210748441348257203823824169716841420493942700607696291992451161 j.val
  caps := ![cap_adv330B3Span2p83_3_0,cap_adv330B3Span2p83_1_12,cap_adv330B3Span2p83_0_1,cap_adv330B3Span2p83_3_3]
  extra := asRow 0 0

private def leaf_adv330B3Span2p83_3_0 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3930481841536987804920649650414025327553216556777512421656358510936071290908468907192911852423508152689745088047854301209075001096043698065275279278480345900426525650915205888289861444578119591592377018185099048987822079184788298764301459981176960 (-28293750172189359/6250000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_3_1 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3899324215705856589467280406897797352006837003717096216591712918890505768695169326434561957849507752242361286082134240338857593022538038916272073923655969638866827142312738016928268399140974401064963311621878072006180426114883860691000720552059008 (-7017365114002874853/1562500000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_3_2 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 3711764143842507442307798156860298819414391651875754686823142949877327984110431063720751710969583410462016650318937499992104762787904847822181347925125366259285081826593090428412117625158683085246268510460887323862133138274555311794001170908065922 (-66798251372283776631/15625000000000000000:ℚ) true)
private def leaf_adv330B3Span2p83_3_3 : ReplayLeaf 21 4 := (decodeReplayLeaf 16 2810486010296665067813477584152454507371969394334426966850726514454261766951615412516265702286595257910210222939234276385419169098084539138445495469110818054484510100408494592958363269253832929874102287767014519977305219342453337638366914983927936 (-1100635541756838153/250000000000000000:ℚ) true)

private def tree_adv330B3Span2p83_3 : ChartTree 21 4 :=
  .split 1 false
    (.leaf leaf_adv330B3Span2p83_3_0)
    (.split 2 false
      (.leaf leaf_adv330B3Span2p83_3_1)
      (.split 2 true
        (.leaf leaf_adv330B3Span2p83_3_2)
        (.leaf leaf_adv330B3Span2p83_3_3)))

private theorem support_adv330B3Span2p83_3 : ∀ j, ((model_adv330B3Span2p83_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_adv330B3Span2p83_3_0_valid : leaf_adv330B3Span2p83_3_0.Valid model_adv330B3Span2p83_3 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv330B3Span2p83_3_0 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_3_1_valid : leaf_adv330B3Span2p83_3_1.Valid model_adv330B3Span2p83_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv330B3Span2p83_3_1 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_3_2_valid : leaf_adv330B3Span2p83_3_2.Valid model_adv330B3Span2p83_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv330B3Span2p83_3_2 (by decide +kernel)
private theorem leaf_adv330B3Span2p83_3_3_valid : leaf_adv330B3Span2p83_3_3.Valid model_adv330B3Span2p83_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B3Span2p83_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv330B3Span2p83_3_3 (by decide +kernel)

private theorem valid_adv330B3Span2p83_3 : tree_adv330B3Span2p83_3.Valid model_adv330B3Span2p83_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B3Span2p83_3_0_valid,⟨leaf_adv330B3Span2p83_3_1_valid,⟨leaf_adv330B3Span2p83_3_2_valid,leaf_adv330B3Span2p83_3_3_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B3Span2p83_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B3Span2p83_3.orders model_adv330B3Span2p83_3.signs := by
    simpa only [model_adv330B3Span2p83_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B3Span2p83_3.orders model_adv330B3Span2p83_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B3Span2p83_3.orders model_adv330B3Span2p83_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B3Span2p83_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B3Span2p83_3_0_valid
    · exact cap_adv330B3Span2p83_1_12_valid
    · exact cap_adv330B3Span2p83_0_1_valid
    · exact cap_adv330B3Span2p83_3_3_valid
  have hExtra : model_adv330B3Span2p83_3.extra.eval (chartPoint p X)≤model_adv330B3Span2p83_3.extra.bound := by
    simp only [model_adv330B3Span2p83_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B3Span2p83_3.signs i (model_adv330B3Span2p83_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B3Span2p83_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_adv330B3Span2p83_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B3Span2p83_3 valid_adv330B3Span2p83_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B3Span2p83_0 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p83_1 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p83_2 p ha hb X h
  · exact middlePrimal_replay_adv330B3Span2p83_3 p ha hb X h

#print axioms solution
