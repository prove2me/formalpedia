-- Prove2me | solution 1 for Hlawka330.advB0Span2p54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:13:04.370104+00:00
-- url     : https://prove2.me/submissions/19041602-8708-449b-a79d-1fbacd2aa767

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p54_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_0_0_valid : cap_adv330B0Span2p54_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_0_1_valid : cap_adv330B0Span2p54_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_0_2_valid : cap_adv330B0Span2p54_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_0_3_valid : cap_adv330B0Span2p54_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_0_4_valid : cap_adv330B0Span2p54_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p54_0 : ChartReplay 64 13 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1323635128727937351800230054970288417703294342836919356166343984504212707820112546583513051433964807274034591977226552447481891082150730511635498471259502657734282459528443201827082204073772209409166805453570983023870870257776520423769712057484851871823559999835882330295944271284326340865838859438540966724822211149702525664478080125244 j.val
  caps := ![cap_adv330B0Span2p54_0_0,cap_adv330B0Span2p54_0_1,cap_adv330B0Span2p54_0_2,cap_adv330B0Span2p54_0_3,cap_adv330B0Span2p54_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_0_0 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 3062721237899026095825927883069433435627434867223588245196215786481989758608604270057645428527133058610802206165794842458210899613016647752540221968412024585118632998687027738905493434419558679727879387624625901179514164631722434756301977006600448 (-2029455071296238254047/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_0_1 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2694184950969924561366671119723365848828203786550351545160079989908823878642934219860981638007902407677118128362726938727336346813434416319818964493357333617999667694824073381690750440557583553059936513071849771673071340316196956133505476580343938 (-2076966078694797868947/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_0_2 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 3070000026825799210518835850464876755026210191841135005579821115327803459458920533236829945986337460606199888061887844209409944867161751670064845751689584533174647987809984387921303679748668564415663193109046643349584480316966824867838737148690691 (-2021644872552884948043/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_0_3 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 3013290231077763851974795671664747663799761006069737361162817709390598084237598813375119294548316795938047057644419914993454635818472108005863652223191064033824220535402358312484472237628676089174345824794380536468005330492099392046503712258531458 (-2016724520771202719451/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p54_0 : ChartTree 13 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p54_0_0)
        (.leaf leaf_adv330B0Span2p54_0_1))
      (.leaf leaf_adv330B0Span2p54_0_2))
    (.leaf leaf_adv330B0Span2p54_0_3)

private theorem support_adv330B0Span2p54_0 : ∀ j, ((model_adv330B0Span2p54_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_0_0_valid : leaf_adv330B0Span2p54_0_0.Valid model_adv330B0Span2p54_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv330B0Span2p54_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_0_1_valid : leaf_adv330B0Span2p54_0_1.Valid model_adv330B0Span2p54_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p54_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_0_2_valid : leaf_adv330B0Span2p54_0_2.Valid model_adv330B0Span2p54_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p54_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_0_3_valid : leaf_adv330B0Span2p54_0_3.Valid model_adv330B0Span2p54_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p54_0_3 (by decide +kernel)

private theorem valid_adv330B0Span2p54_0 : tree_adv330B0Span2p54_0.Valid model_adv330B0Span2p54_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p54_0_0_valid,leaf_adv330B0Span2p54_0_1_valid⟩,leaf_adv330B0Span2p54_0_2_valid⟩,leaf_adv330B0Span2p54_0_3_valid⟩

theorem middlePrimal_replay_adv330B0Span2p54_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_0.orders model_adv330B0Span2p54_0.signs := by
    simpa only [model_adv330B0Span2p54_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_0.orders model_adv330B0Span2p54_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_0.orders model_adv330B0Span2p54_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p54_0_0_valid
    · exact cap_adv330B0Span2p54_0_1_valid
    · exact cap_adv330B0Span2p54_0_2_valid
    · exact cap_adv330B0Span2p54_0_3_valid
    · exact cap_adv330B0Span2p54_0_4_valid
  have hExtra : model_adv330B0Span2p54_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_0.extra.bound := by
    simp only [model_adv330B0Span2p54_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_0.signs i (model_adv330B0Span2p54_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_0 valid_adv330B0Span2p54_0

private def model_adv330B0Span2p54_1 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 146040986445522996773280608888551345156026715809318894221150469754894264629163311052319747381403732816316340010870375585592638685197185719380360851679365135469474532233164042076359000306182747541552439564377743032321 (-99400051132803972327/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p54_1 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p54_1_0

private theorem support_adv330B0Span2p54_1 : ∀ j, ((model_adv330B0Span2p54_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_1_0_valid : leaf_adv330B0Span2p54_1_0.Valid model_adv330B0Span2p54_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p54_1_0 (by decide +kernel)

private theorem valid_adv330B0Span2p54_1 : tree_adv330B0Span2p54_1.Valid model_adv330B0Span2p54_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p54_1_0_valid

theorem middlePrimal_replay_adv330B0Span2p54_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_1.orders model_adv330B0Span2p54_1.signs := by
    simpa only [model_adv330B0Span2p54_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_1.orders model_adv330B0Span2p54_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_1.orders model_adv330B0Span2p54_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p54_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_1.extra.bound := by
    simp only [model_adv330B0Span2p54_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_1.signs i (model_adv330B0Span2p54_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_1 valid_adv330B0Span2p54_1

private def model_adv330B0Span2p54_2 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 146040986445522996773280608888551913364928907086300375802521205841885003043442179511892331839781106200864635831793384091244539088541157532748497116031168885198421534845518776723412127159729743616625183174881622753281 (-99400050892514776269/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p54_2 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p54_2_0

private theorem support_adv330B0Span2p54_2 : ∀ j, ((model_adv330B0Span2p54_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_2_0_valid : leaf_adv330B0Span2p54_2_0.Valid model_adv330B0Span2p54_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p54_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p54_2 : tree_adv330B0Span2p54_2.Valid model_adv330B0Span2p54_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p54_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p54_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_2.orders model_adv330B0Span2p54_2.signs := by
    simpa only [model_adv330B0Span2p54_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_2.orders model_adv330B0Span2p54_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_2.orders model_adv330B0Span2p54_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p54_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_2.extra.bound := by
    simp only [model_adv330B0Span2p54_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_2.signs i (model_adv330B0Span2p54_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_2 valid_adv330B0Span2p54_2
private def cap_adv330B0Span2p54_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_3_0_valid : cap_adv330B0Span2p54_3_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_3_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_3_2_valid : cap_adv330B0Span2p54_3_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_3_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_3_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_3_4_valid : cap_adv330B0Span2p54_3_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_3_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_3_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_3_6_valid : cap_adv330B0Span2p54_3_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_3_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p54_3_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p54_3_7_valid : cap_adv330B0Span2p54_3_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p54_3_7) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p54_3 : ChartReplay 64 51 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 754176640090952232930465744508377344238148681940405038569621444627364838046801064070147366062115437689388053028788550730170041049587814907972870495303778357630697431869688887616507020920854897917417854272967574932660521179658060243114674303155589475614942368914671011047042412729798082201696057931511803317046477336395872153436846994157504653460748012012481553078012642059739462816857753571764267589373929976603803196149886508666610798120861259938280227710062342918903115460881211369069769329821553464444315920315558533865536450405391201018677222928778715300572508079994212235761419590976132152193268241021479252563588613603959916233397573284361604493501433704006878075277843411061819811695567455114725547317420535423429564259488276816097562766861931655264495494506087450255881017097973679619049284972686933411948099667913645712658178650605350468693137143528723443860239997675856123275490714921713212058863431930602131917419160504552599667028377557194379314681695523402927380551057890396098995435209649465735997691389940190044178595227205634063359456869560650083234579114634490112326933595407409058105830068306757449817342437777074829186368114080040478510027222115682615122390545901610350320302527201116809054646503770210963168938967715924952598633808021173019177138859104737971158274268181166788694159575408071140148867 j.val
  caps := ![cap_adv330B0Span2p54_3_0,cap_adv330B0Span2p54_0_0,cap_adv330B0Span2p54_3_2,cap_adv330B0Span2p54_0_1,cap_adv330B0Span2p54_3_4,cap_adv330B0Span2p54_0_2,cap_adv330B0Span2p54_3_6,cap_adv330B0Span2p54_3_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_3_0 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3630577655974184620768829203879886954156818166741138348440718300291071718628109982188189942226396692459146992368886943544359951565555544303878967259918633086975390056460787170148787204540446546976901986221897038365441819510351999929383922123686021 (-2090790104176309533/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_1 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3486142680939240949102679073193472076330674059593489181027031610883991151416442169101543367793254193914020783690023745513161866111273712490760104421618548649472136157240586601925990929696747432313942022598372300532016471134381644425326290845286533 (-501903090140903529/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_2 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3395343807468088867120793070081067160397500418145919337600449391842580397537494527836576624439741054765596748455104967689387993449214239634655284165745223005972302191479672569844437107292069409991174866752779815913259171476131011789406916372177025 (-204677720416804069767/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_3 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3524763612159030571129405984496592074520903933323261052558556120550819986107100531789836967764702028777763684114751730222364545413891650896899714811443445791905272604836636929420130875521573943999508801478471415778307159749547168448458366461792385 (-204453649650874870479/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_4 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3586092753046236179897624744022697047362997374900669295566067664574049979578349488147070361631676171256857160973254414998728909474650393174576863182390302979921756954617667765352495214923066278866978268014690089675644042270733549102877364743368839 (-258146496926995652511/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_5 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3476065201329717821991958699744777309850559352403262733139015531773695600927510224338371134371856205078350454964293401091422117278982968435393699167418155788633358324129872628252827957431410084916364776376200501791573878377959116566631574413640196 (-125113056388108823859/31250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_6 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3472313609709418786117341826684034376643093925349676626716149329302692880639856896946204539689765780523484718483591372925022335645286259550449613536780640785367537094934791006584096100991799187223872910870171166247865212517920935759958030326616580 (-1999648450919487948063/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_7 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3545606236413398350449770018033064838981633283264397747164475502674931399751357385438300617074854065556279821847533820449412035551749089044548986776710439188864984947590118126482426703949821833625690663088970652076024075892912248900545010571514372 (-1020928237569512945799/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_8 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2277478328698276753880954743652945932503171456268760328415297278232309727348406412037757894277169097224542306590364127418442482785683550509816214613254517412703556619757580301227832753568740298444731385658888828437690143690883872096118054189973633 (-2090769185712807843/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_9 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2272928633053611116140890471685741929382298776009289714747171897424519559327799645789569424388287453110884223796030961934433267853589228540283398710629887519894397710302434099662230675675487158079075706265800151400194522802489927934794351075758209 (-418007591592083499/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_10 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2755018392706068109718050845434252364743415730520231082263308253642327980485400581454889502684905684233479202908022357894368992127088250708467920677096043973074935782684773489728896295546290269019721230408683845020793077046260205173329084251537669 (-1037647873787184087/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_11 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2183460705682033913761937411489459014321393967278322547299785282595017197989407146489786365010243748263819908555176306801768036092442744247411787651822750822518326873612976959435329239584216638334993680086942658291370479358222804630760468391297285 (-41556097188030303/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_12 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 2781446494878297435221898920406913676476987664062559527483745367751286545995279104380263711547830343101656832643627989309994703415272617698483458671984692418518951591481223883596542975490022417545958212963926791242002974588981898234513469686841604 (-20816222195315541/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p54_3_13 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 1556756273215053650816735174660710449204942042225460560154508794668513573443050111793491247006390902537899157121633248850252827370179207115391137761334695659032768222639097535663216922023796852912283575955828233946843812913643889674168774262063364 (-10460928773437899/2500000000000000:ℚ) true)

private def tree_adv330B0Span2p54_3 : ChartTree 51 8 :=
  .split 1 false
    (.split 2 true
      (.leaf leaf_adv330B0Span2p54_3_0)
      (.split 2 false
        (.leaf leaf_adv330B0Span2p54_3_1)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p54_3_2)
          (.leaf leaf_adv330B0Span2p54_3_3))))
    (.split 1 true
      (.leaf leaf_adv330B0Span2p54_3_4)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv330B0Span2p54_3_5)
          (.leaf leaf_adv330B0Span2p54_3_6))
        (.split 2 true
          (.leaf leaf_adv330B0Span2p54_3_7)
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv330B0Span2p54_3_8)
              (.leaf leaf_adv330B0Span2p54_3_9))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_adv330B0Span2p54_3_10)
                (.leaf leaf_adv330B0Span2p54_3_11))
              (.split 2 false
                (.leaf leaf_adv330B0Span2p54_3_12)
                (.leaf leaf_adv330B0Span2p54_3_13)))))))

private theorem support_adv330B0Span2p54_3 : ∀ j, ((model_adv330B0Span2p54_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_3_0_valid : leaf_adv330B0Span2p54_3_0.Valid model_adv330B0Span2p54_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false) leaf_adv330B0Span2p54_3_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_1_valid : leaf_adv330B0Span2p54_3_1.Valid model_adv330B0Span2p54_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false false) leaf_adv330B0Span2p54_3_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_2_valid : leaf_adv330B0Span2p54_3_2.Valid model_adv330B0Span2p54_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false) leaf_adv330B0Span2p54_3_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_3_valid : leaf_adv330B0Span2p54_3_3.Valid model_adv330B0Span2p54_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) leaf_adv330B0Span2p54_3_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_4_valid : leaf_adv330B0Span2p54_3_4.Valid model_adv330B0Span2p54_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p54_3_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_5_valid : leaf_adv330B0Span2p54_3_5.Valid model_adv330B0Span2p54_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) leaf_adv330B0Span2p54_3_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_6_valid : leaf_adv330B0Span2p54_3_6.Valid model_adv330B0Span2p54_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_adv330B0Span2p54_3_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_7_valid : leaf_adv330B0Span2p54_3_7.Valid model_adv330B0Span2p54_3 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv330B0Span2p54_3_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_8_valid : leaf_adv330B0Span2p54_3_8.Valid model_adv330B0Span2p54_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv330B0Span2p54_3_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_9_valid : leaf_adv330B0Span2p54_3_9.Valid model_adv330B0Span2p54_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv330B0Span2p54_3_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_10_valid : leaf_adv330B0Span2p54_3_10.Valid model_adv330B0Span2p54_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_adv330B0Span2p54_3_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_11_valid : leaf_adv330B0Span2p54_3_11.Valid model_adv330B0Span2p54_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p54_3_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_12_valid : leaf_adv330B0Span2p54_3_12.Valid model_adv330B0Span2p54_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv330B0Span2p54_3_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p54_3_13_valid : leaf_adv330B0Span2p54_3_13.Valid model_adv330B0Span2p54_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv330B0Span2p54_3_13 (by decide +kernel)

private theorem valid_adv330B0Span2p54_3 : tree_adv330B0Span2p54_3.Valid model_adv330B0Span2p54_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p54_3_0_valid,⟨leaf_adv330B0Span2p54_3_1_valid,⟨leaf_adv330B0Span2p54_3_2_valid,leaf_adv330B0Span2p54_3_3_valid⟩⟩⟩,⟨leaf_adv330B0Span2p54_3_4_valid,⟨⟨leaf_adv330B0Span2p54_3_5_valid,leaf_adv330B0Span2p54_3_6_valid⟩,⟨leaf_adv330B0Span2p54_3_7_valid,⟨⟨leaf_adv330B0Span2p54_3_8_valid,leaf_adv330B0Span2p54_3_9_valid⟩,⟨⟨leaf_adv330B0Span2p54_3_10_valid,leaf_adv330B0Span2p54_3_11_valid⟩,⟨leaf_adv330B0Span2p54_3_12_valid,leaf_adv330B0Span2p54_3_13_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p54_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_3.orders model_adv330B0Span2p54_3.signs := by
    simpa only [model_adv330B0Span2p54_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_3.orders model_adv330B0Span2p54_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_3.orders model_adv330B0Span2p54_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p54_3_0_valid
    · exact cap_adv330B0Span2p54_0_0_valid
    · exact cap_adv330B0Span2p54_3_2_valid
    · exact cap_adv330B0Span2p54_0_1_valid
    · exact cap_adv330B0Span2p54_3_4_valid
    · exact cap_adv330B0Span2p54_0_2_valid
    · exact cap_adv330B0Span2p54_3_6_valid
    · exact cap_adv330B0Span2p54_3_7_valid
  have hExtra : model_adv330B0Span2p54_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_3.extra.bound := by
    simp only [model_adv330B0Span2p54_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_3.signs i (model_adv330B0Span2p54_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_3 valid_adv330B0Span2p54_3

private def model_adv330B0Span2p54_4 : ChartReplay 64 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2475383233414876573382393271438145643957408954242617974731882475873050942981075284050279163890908033543911749869178731717319646626607372807338635757380975975718300798102468798114583 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_4_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 3495080164503123647241550015359929388688555796152358897510507161290608013522995708365296648792823845946620353196047737962713224224539611785422530034799605394119756136611604578866478350727765268990434142196608482666359984886439422327343867277615138 (-80510373737922303/20000000000000000:ℚ) true)

private def tree_adv330B0Span2p54_4 : ChartTree 7 0 :=
  .leaf leaf_adv330B0Span2p54_4_0

private theorem support_adv330B0Span2p54_4 : ∀ j, ((model_adv330B0Span2p54_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_4_0_valid : leaf_adv330B0Span2p54_4_0.Valid model_adv330B0Span2p54_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p54_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p54_4 : tree_adv330B0Span2p54_4.Valid model_adv330B0Span2p54_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p54_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p54_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_4.orders model_adv330B0Span2p54_4.signs := by
    simpa only [model_adv330B0Span2p54_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_4.orders model_adv330B0Span2p54_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_4.orders model_adv330B0Span2p54_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p54_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_4.extra.bound := by
    simp only [model_adv330B0Span2p54_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_4.signs i (model_adv330B0Span2p54_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_4 valid_adv330B0Span2p54_4

private def model_adv330B0Span2p54_5 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1649561896376185782743656084766964274595473826747625021837270647478264952128447221605645476699936256787995412547824812920209579676 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_5_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3402735431701592445096600327901407488441388917233932957178649195860411154947377240583646038376948837804701381808889776069282173952844642710014477345786152416773072615628896296919921525372691204535070913667779922763109480126548094297018789149016098 (-979789750974962529/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p54_5 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p54_5_0

private theorem support_adv330B0Span2p54_5 : ∀ j, ((model_adv330B0Span2p54_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_5_0_valid : leaf_adv330B0Span2p54_5_0.Valid model_adv330B0Span2p54_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p54_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p54_5 : tree_adv330B0Span2p54_5.Valid model_adv330B0Span2p54_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p54_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p54_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_5.orders model_adv330B0Span2p54_5.signs := by
    simpa only [model_adv330B0Span2p54_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_5.orders model_adv330B0Span2p54_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_5.orders model_adv330B0Span2p54_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p54_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_5.extra.bound := by
    simp only [model_adv330B0Span2p54_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_5.signs i (model_adv330B0Span2p54_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_5 valid_adv330B0Span2p54_5

private def model_adv330B0Span2p54_6 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 127628669925225113375742731647031159951632089829917293547440672060046477430134173299926255455708610222766643544926276311996252738402725528512723225819127452 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p54_6_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3373336833287240904966341486913192387703908709566652098714940379442690049991404568955073653356757808978879988328628643131101650791003326717597580320507652708098890908711398036556571661046700521165157903141118360823547493108274401848048315978559522 (-485662333939239003/125000000000000000:ℚ) true)

private def tree_adv330B0Span2p54_6 : ChartTree 6 0 :=
  .leaf leaf_adv330B0Span2p54_6_0

private theorem support_adv330B0Span2p54_6 : ∀ j, ((model_adv330B0Span2p54_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p54_6_0_valid : leaf_adv330B0Span2p54_6_0.Valid model_adv330B0Span2p54_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p54_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p54_6_0 (by decide +kernel)

private theorem valid_adv330B0Span2p54_6 : tree_adv330B0Span2p54_6.Valid model_adv330B0Span2p54_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p54_6_0_valid

theorem middlePrimal_replay_adv330B0Span2p54_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p54_6.orders model_adv330B0Span2p54_6.signs := by
    simpa only [model_adv330B0Span2p54_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p54_6.orders model_adv330B0Span2p54_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p54_6.orders model_adv330B0Span2p54_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p54_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p54_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p54_6.extra.bound := by
    simp only [model_adv330B0Span2p54_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p54_6.signs i (model_adv330B0Span2p54_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p54_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p54_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p54_6 valid_adv330B0Span2p54_6
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p54_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p54_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p54_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p54_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p54_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p54_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p54_6 p ha hb X h

#print axioms solution
