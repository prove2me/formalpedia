-- Prove2me | solution 1 for Hlawka350.advB1Span8p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:17:07.19391+00:00
-- url     : https://prove2.me/submissions/e130d86e-a594-4549-8af0-bd4fdd327a4a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_56_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_56_0_valid : cap_adv350B1Span8_56_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_56_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_56_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_56_1_valid : cap_adv350B1Span8_56_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_56_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_56_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_56_2_valid : cap_adv350B1Span8_56_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_56_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_56_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_56_3_valid : cap_adv350B1Span8_56_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_56_3) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_56_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_56_4_valid : cap_adv350B1Span8_56_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_56_4) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_56_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_56_5_valid : cap_adv350B1Span8_56_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_56_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_56 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 760071796045531271242006880118215267857372935476945857328815520372977492996033629741661664074214517425505167036408318868191447095992835051365092405056838497920878476635712222666503593408925765798630285094143570511321552658019781445203782372183220391724064245663080437173004267206581479445940633403620025166978334804745771513094244485605669879507160801975644564050196339780196169218062308930919882511448874623740144905974286033045892719522670641859873438808722209005092553354738382506750613683720460377938017489180500710458802744493287359441266 j.val
  caps := ![cap_adv350B1Span8_56_0,cap_adv350B1Span8_56_1,cap_adv350B1Span8_56_2,cap_adv350B1Span8_56_3,cap_adv350B1Span8_56_4,cap_adv350B1Span8_56_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_56_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4126609764961028064499301359340958811053425845041415087223129421370060219109198966178855459223849584886863775416229718261734276474019367381735720131496246257994130717209256957010062590079331403806066325577246137366875631898506527710127660436914432 (-9505787425789059/2000000000000000:ℚ) true)
private def leaf_adv350B1Span8_56_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3827109384975384748232782050684567922457365699905918162865135123887155340988766488758432577454712416190097596292157731999725568381563822208758994209967314644441097210322370188204989187832984117988114663381759351210864544873339234321345320209981570 (-5509923747396609/1250000000000000:ℚ) true)
private def leaf_adv350B1Span8_56_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3923042942123031449446181330519870007092626850229308487645766198293445547569670545118169622107669686594021711473664980135069895238015761384652072109976171287421870222533289353313382940972706230793490270546325105175459347877563484247039073310335104 (-112960802368165803/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_56_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4091473314080252318955791545777222799911026543253552852173390562477510347170486554866278983711027100479312346598109992366980168037567493681565155751135570302751102610684920820326083575708467614688104756777869326562459583734149086600031812090216580 (-117810616538283603/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_56_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4096835882359376598485249227076677604927965918184051798491109378982437462310205347109008181464159668984233836402528144737316986541319081463640915721942003005331974963830893069226852374999378505594005616990803185896460726232586543899360999174033542 (-117965029472937/25000000000000:ℚ) true)

private def tree_adv350B1Span8_56 : ChartTree 21 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_56_0)
          (.leaf leaf_adv350B1Span8_56_1))
        (.leaf leaf_adv350B1Span8_56_2))
      (.leaf leaf_adv350B1Span8_56_3))
    (.leaf leaf_adv350B1Span8_56_4)

private theorem support_adv350B1Span8_56 : ∀ j, ((model_adv350B1Span8_56.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_56_0_valid : leaf_adv350B1Span8_56_0.Valid model_adv350B1Span8_56 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B1Span8_56_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_56_1_valid : leaf_adv350B1Span8_56_1.Valid model_adv350B1Span8_56 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_56) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_56_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_56_2_valid : leaf_adv350B1Span8_56_2.Valid model_adv350B1Span8_56 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_56) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B1Span8_56_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_56_3_valid : leaf_adv350B1Span8_56_3.Valid model_adv350B1Span8_56 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_56) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_56_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_56_4_valid : leaf_adv350B1Span8_56_4.Valid model_adv350B1Span8_56 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_56) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_56_4 (by decide +kernel)

private theorem valid_adv350B1Span8_56 : tree_adv350B1Span8_56.Valid model_adv350B1Span8_56 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_56_0_valid,leaf_adv350B1Span8_56_1_valid⟩,leaf_adv350B1Span8_56_2_valid⟩,leaf_adv350B1Span8_56_3_valid⟩,leaf_adv350B1Span8_56_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_56 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_56.orders model_adv350B1Span8_56.signs := by
    simpa only [model_adv350B1Span8_56,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_56.orders model_adv350B1Span8_56.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_56.orders model_adv350B1Span8_56.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_56.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_56_0_valid
    · exact cap_adv350B1Span8_56_1_valid
    · exact cap_adv350B1Span8_56_2_valid
    · exact cap_adv350B1Span8_56_3_valid
    · exact cap_adv350B1Span8_56_4_valid
    · exact cap_adv350B1Span8_56_5_valid
  have hExtra : model_adv350B1Span8_56.extra.eval (chartPoint p X)≤model_adv350B1Span8_56.extra.bound := by
    simp only [model_adv350B1Span8_56,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_56.signs i (model_adv350B1Span8_56.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_56 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_56,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_56 valid_adv350B1Span8_56

private def model_adv350B1Span8_57 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 804635820175063821425823931983347484202273906114845198141052024412860803291100731598258948145591651979140682678263886225028873312 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_57_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 915719323148838745789765072869691468420175393301416770472934257646431960858106966352666532070549508434787393389849980444837955818598957790497954316750232328495141987738213527068655419161100141238323165083391675384059606925804609570 (-118748150974549527/25000000000000000:ℚ) true)

private def tree_adv350B1Span8_57 : ChartTree 5 0 :=
  .leaf leaf_adv350B1Span8_57_0

private theorem support_adv350B1Span8_57 : ∀ j, ((model_adv350B1Span8_57.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_57_0_valid : leaf_adv350B1Span8_57_0.Valid model_adv350B1Span8_57 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_57) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_57_0 (by decide +kernel)

private theorem valid_adv350B1Span8_57 : tree_adv350B1Span8_57.Valid model_adv350B1Span8_57 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_57_0_valid

theorem middlePrimal_replay_adv350B1Span8_57 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_57.orders model_adv350B1Span8_57.signs := by
    simpa only [model_adv350B1Span8_57,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_57.orders model_adv350B1Span8_57.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_57.orders model_adv350B1Span8_57.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_57.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_57.extra.eval (chartPoint p X)≤model_adv350B1Span8_57.extra.bound := by
    simp only [model_adv350B1Span8_57,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_57.signs i (model_adv350B1Span8_57.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_57 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_57,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_57 valid_adv350B1Span8_57

private def model_adv350B1Span8_58 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 44101933128733608138501009913165591861175047426771945708041574997112144323998835040990471058383836660176086917726769822830443313029494812992461044823555168 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_58_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4118213875241297413315941867859998833754099859087049584103706092387660973505002511816895641031740480211704903780716179716377562405392201857767180850003754035860077145680967276668159318807714721058043490490457070974730505801691210117807411880194082 (-237161177466746379/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_58 : ChartTree 6 0 :=
  .leaf leaf_adv350B1Span8_58_0

private theorem support_adv350B1Span8_58 : ∀ j, ((model_adv350B1Span8_58.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_58_0_valid : leaf_adv350B1Span8_58_0.Valid model_adv350B1Span8_58 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_58) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_58_0 (by decide +kernel)

private theorem valid_adv350B1Span8_58 : tree_adv350B1Span8_58.Valid model_adv350B1Span8_58 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_58_0_valid

theorem middlePrimal_replay_adv350B1Span8_58 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_58.orders model_adv350B1Span8_58.signs := by
    simpa only [model_adv350B1Span8_58,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_58.orders model_adv350B1Span8_58.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_58.orders model_adv350B1Span8_58.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_58.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_58.extra.eval (chartPoint p X)≤model_adv350B1Span8_58.extra.bound := by
    simp only [model_adv350B1Span8_58,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_58.signs i (model_adv350B1Span8_58.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_58 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_58,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_58 valid_adv350B1Span8_58
private def cap_adv350B1Span8_59_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_59_1_valid : cap_adv350B1Span8_59_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_59_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_59 : ChartReplay 64 17 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 73630701285271900472657791455219000688493974251681433323450003168295376371396709482736853298990129172953056774743647186787278398989308936886326510310018624355666218650298604890457276112241468518140588440699075741255633846272067268838787106261741370112020438633277390290662393966244921899628084154334696180968087422263525701160177964537375176221613295610984320126850383197104895474210418160404942972992712504903930812478965567295932687383648 j.val
  caps := ![cap_adv350B1Span8_56_1,cap_adv350B1Span8_59_1,cap_adv350B1Span8_56_0,cap_adv350B1Span8_56_4,cap_adv350B1Span8_56_5,cap_adv350B1Span8_56_3]
  extra := asRow 0 0

private def leaf_adv350B1Span8_59_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4120415726538442325962677476542006091172537476060295594722446132065991042366996491928242256778666734509903626746267288058929433547885909472944399174984043702198775822651105775049164194001530082532576698221842855376705424331940168658914522949963904 (-2372879795539101/500000000000000:ℚ) true)
private def leaf_adv350B1Span8_59_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3960106996160469146142644886553393189708358478333408605849224689018270128466787552618613599888563480615826120571975676844597653118026154170450010896129087313683081468744312957146765238009926371256446794680793661162992563143150306316164357949595778 (-228056061121420809/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_59_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3775664403373010741584784303120975976072806942731268711151175240162224070768606900620973605633481373943344636160305653730795839889416335979712541781443176376230383831654533886427124429095826726799236348779911887562491236365028265523558098568888450 (-1698705592282947/390625000000000:ℚ) true)
private def leaf_adv350B1Span8_59_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3916663267220511382954814355607615911304699245584824534571159803386711449889453911826404065839612389716798303024536974067886261302194971757083651814757409816449771643286716548496723453362643531680142647819235725559546980304155215503894010056188034 (-225554208412098249/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_59 : ChartTree 17 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv350B1Span8_59_0)
        (.leaf leaf_adv350B1Span8_59_1))
      (.leaf leaf_adv350B1Span8_59_2))
    (.leaf leaf_adv350B1Span8_59_3)

private theorem support_adv350B1Span8_59 : ∀ j, ((model_adv350B1Span8_59.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_59_0_valid : leaf_adv350B1Span8_59_0.Valid model_adv350B1Span8_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B1Span8_59_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_59_1_valid : leaf_adv350B1Span8_59_1.Valid model_adv350B1Span8_59 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_59_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_59_2_valid : leaf_adv350B1Span8_59_2.Valid model_adv350B1Span8_59 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_59) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_59_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_59_3_valid : leaf_adv350B1Span8_59_3.Valid model_adv350B1Span8_59 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_59) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B1Span8_59_3 (by decide +kernel)

private theorem valid_adv350B1Span8_59 : tree_adv350B1Span8_59.Valid model_adv350B1Span8_59 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B1Span8_59_0_valid,leaf_adv350B1Span8_59_1_valid⟩,leaf_adv350B1Span8_59_2_valid⟩,leaf_adv350B1Span8_59_3_valid⟩

theorem middlePrimal_replay_adv350B1Span8_59 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_59.orders model_adv350B1Span8_59.signs := by
    simpa only [model_adv350B1Span8_59,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_59.orders model_adv350B1Span8_59.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_59.orders model_adv350B1Span8_59.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_59.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_56_1_valid
    · exact cap_adv350B1Span8_59_1_valid
    · exact cap_adv350B1Span8_56_0_valid
    · exact cap_adv350B1Span8_56_4_valid
    · exact cap_adv350B1Span8_56_5_valid
    · exact cap_adv350B1Span8_56_3_valid
  have hExtra : model_adv350B1Span8_59.extra.eval (chartPoint p X)≤model_adv350B1Span8_59.extra.bound := by
    simp only [model_adv350B1Span8_59,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_59.signs i (model_adv350B1Span8_59.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_59 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_59,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_59 valid_adv350B1Span8_59
private def model_adv350B1Span8_60 : ChartReplay 64 21 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 2633877620543204099865217533854357773199895369645172566236072610132299661474765258536476558417722256383045331966925649559035881412381096554129764625233908072943559591235832463662271535646054696498439676282787921975264545647061351575435753944170847433759144098153661108779259574920803824250716213897136119640079589712038082363695472850682575060756019112622704195016974297416546308191106136511399068869549915585807565453030508008565157887916619110567514646782493260592397915516764402542748389114699683853396396611140876784686001944441970900339619 j.val
  caps := ![cap_adv350B1Span8_56_1,cap_adv350B1Span8_56_0,cap_adv350B1Span8_56_2,cap_adv350B1Span8_56_3,cap_adv350B1Span8_56_4,cap_adv350B1Span8_56_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_60_0 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4126475440935909387511709365392957441888214069104523346295383949184574637103521882599666871137824305259225604053754766548284620027986014652848090343572506215967276266292738871771077416564494947978356618765465685916624414644859315497989335663747202 (-475273900577703981/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_60_1 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3787021698955813017321223837750862811473376021820058139050166970951743186303725409275840609985545374157481375777191554281359813569153429057275019704418501028013730954272052183578351065737852530646760814296406625534407774801515233354986629228011648 (-5452209150936783/1250000000000000:ℚ) true)
private def leaf_adv350B1Span8_60_2 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3882828485688441176196732125153530166594075674494018978272606752860202400560449305833977448296069524518131592541942365708286147876750554183023578476237733232039756385389578515646834478741714216537369024743949993435877007561334545260256537688379520 (-4472114384247801/1000000000000000:ℚ) true)
private def leaf_adv350B1Span8_60_3 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 3986935179198671299002075567122839107540726832384604986823583471063367360777478421429469667259294088945595631479566113956097320207575333620576104324885125206653141675764837641965106481060315761727854188995593153880307005230470916558516617997328514 (-459202107593976951/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_60_4 : ReplayLeaf 21 6 := (decodeReplayLeaf 16 4089159356790454542846331118866669726733151280826786656453024480963745282636252844028168502075267927348366221023862845614493497356422443091110034432538209839873081884459964941655678039726962842475299558776954598002920929567410095556235159163883650 (-47097595606781643/10000000000000000:ℚ) true)

private def tree_adv350B1Span8_60 : ChartTree 21 6 :=
  .split 2 true
    (.split 2 false
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv350B1Span8_60_0)
          (.leaf leaf_adv350B1Span8_60_1))
        (.leaf leaf_adv350B1Span8_60_2))
      (.leaf leaf_adv350B1Span8_60_3))
    (.leaf leaf_adv350B1Span8_60_4)

private theorem support_adv350B1Span8_60 : ∀ j, ((model_adv350B1Span8_60.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_60_0_valid : leaf_adv350B1Span8_60_0.Valid model_adv350B1Span8_60 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_adv350B1Span8_60_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_60_1_valid : leaf_adv350B1Span8_60_1.Valid model_adv350B1Span8_60 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_60) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B1Span8_60_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_60_2_valid : leaf_adv350B1Span8_60_2.Valid model_adv350B1Span8_60 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_60) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_60_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_60_3_valid : leaf_adv350B1Span8_60_3.Valid model_adv350B1Span8_60 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_60) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_60_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_60_4_valid : leaf_adv350B1Span8_60_4.Valid model_adv350B1Span8_60 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_60) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_60_4 (by decide +kernel)

private theorem valid_adv350B1Span8_60 : tree_adv350B1Span8_60.Valid model_adv350B1Span8_60 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_60_0_valid,leaf_adv350B1Span8_60_1_valid⟩,leaf_adv350B1Span8_60_2_valid⟩,leaf_adv350B1Span8_60_3_valid⟩,leaf_adv350B1Span8_60_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_60 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_60.orders model_adv350B1Span8_60.signs := by
    simpa only [model_adv350B1Span8_60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_60.orders model_adv350B1Span8_60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_60.orders model_adv350B1Span8_60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_60.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_56_1_valid
    · exact cap_adv350B1Span8_56_0_valid
    · exact cap_adv350B1Span8_56_2_valid
    · exact cap_adv350B1Span8_56_3_valid
    · exact cap_adv350B1Span8_56_4_valid
    · exact cap_adv350B1Span8_56_5_valid
  have hExtra : model_adv350B1Span8_60.extra.eval (chartPoint p X)≤model_adv350B1Span8_60.extra.bound := by
    simp only [model_adv350B1Span8_60,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_60.signs i (model_adv350B1Span8_60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_60 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_60 valid_adv350B1Span8_60

private def model_adv350B1Span8_61 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 250582602192007585490699840257068276550431767286560690103910292227356523166816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_61_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4103950080726769271744680739972819473997342299849141517208186906960528648590486993598637018807903814944129885495832743054763016042676966062268599784728108363542922447338748574364458149523787935065753928216982012958915721050450536050983273552511010 (-29542468442891259/6250000000000000:ℚ) true)

private def tree_adv350B1Span8_61 : ChartTree 3 0 :=
  .leaf leaf_adv350B1Span8_61_0

private theorem support_adv350B1Span8_61 : ∀ j, ((model_adv350B1Span8_61.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_61_0_valid : leaf_adv350B1Span8_61_0.Valid model_adv350B1Span8_61 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_61) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_61_0 (by decide +kernel)

private theorem valid_adv350B1Span8_61 : tree_adv350B1Span8_61.Valid model_adv350B1Span8_61 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_61_0_valid

theorem middlePrimal_replay_adv350B1Span8_61 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_61.orders model_adv350B1Span8_61.signs := by
    simpa only [model_adv350B1Span8_61,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_61.orders model_adv350B1Span8_61.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_61.orders model_adv350B1Span8_61.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_61.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_61.extra.eval (chartPoint p X)≤model_adv350B1Span8_61.extra.bound := by
    simp only [model_adv350B1Span8_61,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_61.signs i (model_adv350B1Span8_61.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_61 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_61,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_61 valid_adv350B1Span8_61

private def model_adv350B1Span8_62 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 250582602192007585490699840257068276550431767286560690103910292227356523166816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_62_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 13 44461562686248420140502878106048945830839351762793423629114806839589347512253834430597636997468640781471847833200872192835463250891432494161186841934030336700636597040766394521067697289151707704651776 (-14850394774906533/3125000000000000:ℚ) true)

private def tree_adv350B1Span8_62 : ChartTree 3 0 :=
  .leaf leaf_adv350B1Span8_62_0

private theorem support_adv350B1Span8_62 : ∀ j, ((model_adv350B1Span8_62.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_62_0_valid : leaf_adv350B1Span8_62_0.Valid model_adv350B1Span8_62 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_62) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_62_0 (by decide +kernel)

private theorem valid_adv350B1Span8_62 : tree_adv350B1Span8_62.Valid model_adv350B1Span8_62 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_62_0_valid

theorem middlePrimal_replay_adv350B1Span8_62 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_62.orders model_adv350B1Span8_62.signs := by
    simpa only [model_adv350B1Span8_62,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_62.orders model_adv350B1Span8_62.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_62.orders model_adv350B1Span8_62.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_62.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_62.extra.eval (chartPoint p X)≤model_adv350B1Span8_62.extra.bound := by
    simp only [model_adv350B1Span8_62,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_62.signs i (model_adv350B1Span8_62.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_62 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_62,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_62 valid_adv350B1Span8_62
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_56 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_57 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_58 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_59 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_60 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_61 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_62 p ha hb X h

#print axioms solution
