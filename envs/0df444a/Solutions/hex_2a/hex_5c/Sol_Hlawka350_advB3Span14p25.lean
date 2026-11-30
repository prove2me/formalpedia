-- Prove2me | solution 1 for Hlawka350.advB3Span14p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:22:56.663602+00:00
-- url     : https://prove2.me/submissions/c8db6a5d-3613-42a5-9f5a-0bec089e9e1d

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_81_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_81_0_valid : cap_adv350B3Span14_81_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_81_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_81_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_81_1_valid : cap_adv350B3Span14_81_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_81_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_81_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_81_2_valid : cap_adv350B3Span14_81_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_81_2) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_81_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_81_3_valid : cap_adv350B3Span14_81_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_81_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_81_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_81_4_valid : cap_adv350B3Span14_81_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_81_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_81 : ChartReplay 64 25 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 91411443258412158978156348353066276467832582360175784099168255592302358898365161999762290934070930086027201710180820236123101869394169919940466455875005332280964600866854625963709947721763773157634196964360937073338129975322083805318489850188713447273087872676566439383530917880796910331610089589534475722307125742321043723812221134912134674238397345649604160285236762333022349395529107075438363971856807280118552067215957691835794522975244194377014715224217714400264168424896209043439153748844913544174508503615442482917330312678261712399043301180534592564282370594400152492306544973996799486658745544746850566437854985752747998740920812266151654 j.val
  caps := ![cap_adv350B3Span14_81_0,cap_adv350B3Span14_81_1,cap_adv350B3Span14_81_2,cap_adv350B3Span14_81_3,cap_adv350B3Span14_81_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_81_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4314800042329078189240432239729670854389616892252838882150599000277081984800343642146633221062663152545169218373984516701199177466375057406513072797888748724070037523193838256389301939826057495614093529831942672313324954647135766877325468924612738 (-2484822501781714911/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_81_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4162840994414571698324178959075226891003081149714551272842488242158117633994622017550024356807156507788337620037726762977660454617717162231519711371556833803486888825909097821800619893325810159702592944065945374156506610723443570218947366226075778 (-2397311775043797531/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_81_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4212726520188387185367977574552504416843571393184727536145418039674004096836496946108276926269867613674744005757026145956269961183258415647460044976775644383241150984117310489497863578606637808862416481105069520062092282321132888327166562868981890 (-1213020057827364471/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_81_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3994637334948068545090703655333450798096837194837261773163096222812445841982755572890804620854884458565065899207789018596221939695629676388483889018657694356304159009708069074941326553471799358349693973625766219993197783011538253019515804233851010 (-2300446060497290979/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_81_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4094609364618216932965407190756065927489474884217167335545409987988965025161914795619109798653978861550599938667622631575612746182552523593824797717407193732962057932383898049873630585786174670531657757487430304961921515944910605076318533147603074 (-23580183233500839/5000000000000000:ℚ) true)

private def tree_adv350B3Span14_81 : ChartTree 25 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B3Span14_81_0)
          (.leaf leaf_adv350B3Span14_81_1))
        (.leaf leaf_adv350B3Span14_81_2))
      (.leaf leaf_adv350B3Span14_81_3))
    (.leaf leaf_adv350B3Span14_81_4)

private theorem support_adv350B3Span14_81 : ∀ j, ((model_adv350B3Span14_81.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_81_0_valid : leaf_adv350B3Span14_81_0.Valid model_adv350B3Span14_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_81_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_81_1_valid : leaf_adv350B3Span14_81_1.Valid model_adv350B3Span14_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_81_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_81_2_valid : leaf_adv350B3Span14_81_2.Valid model_adv350B3Span14_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B3Span14_81_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_81_3_valid : leaf_adv350B3Span14_81_3.Valid model_adv350B3Span14_81 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_81) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_81_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_81_4_valid : leaf_adv350B3Span14_81_4.Valid model_adv350B3Span14_81 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_81) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_81_4 (by decide +kernel)

private theorem valid_adv350B3Span14_81 : tree_adv350B3Span14_81.Valid model_adv350B3Span14_81 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_81_0_valid,leaf_adv350B3Span14_81_1_valid⟩,leaf_adv350B3Span14_81_2_valid⟩,leaf_adv350B3Span14_81_3_valid⟩,leaf_adv350B3Span14_81_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_81 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_81.orders model_adv350B3Span14_81.signs := by
    simpa only [model_adv350B3Span14_81,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_81.orders model_adv350B3Span14_81.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_81.orders model_adv350B3Span14_81.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_81.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_81_0_valid
    · exact cap_adv350B3Span14_81_1_valid
    · exact cap_adv350B3Span14_81_2_valid
    · exact cap_adv350B3Span14_81_3_valid
    · exact cap_adv350B3Span14_81_4_valid
  have hExtra : model_adv350B3Span14_81.extra.eval (chartPoint p X)≤model_adv350B3Span14_81.extra.bound := by
    simp only [model_adv350B3Span14_81,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_81.signs i (model_adv350B3Span14_81.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_81 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_81,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_81 valid_adv350B3Span14_81
private def cap_adv350B3Span14_82_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_82_1_valid : cap_adv350B3Span14_82_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_82_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_82_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_82_2_valid : cap_adv350B3Span14_82_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_82_2) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_82_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_82_6_valid : cap_adv350B3Span14_82_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_82_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_82_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_82_7_valid : cap_adv350B3Span14_82_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_82_7) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_82_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_82_8_valid : cap_adv350B3Span14_82_8.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_82_8) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_82 : ChartReplay 64 47 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 8776961837491804420275202988336504450940940306066387017087807128585822440069789674166221364728446405113934824910822046308250530597352584794630890897387970693018711987105334051889635908307410315178147090389893340728287749812436427439257949100785241946326019369947857608374531578410033809756691533729614350092007750308818880372938267767232014215375833800595835710380259272830136600398771099265203962864822071609660458014513653945209114707448367793409211222894143538222463180262183642189442904235567485409115874536746483544671689816862241681509684929817456552611023304722824733397559374784042586021650807520248999804739936937674290590759611092338416303772357613102447581464371505407203864581909875670650403158270677885045732307157337711665097827192536410754203694373861353549340165432907479929813906867626500574093714168166091314602500224144767712148177519839282067990296742296383392354919022023398905690576772196346553646741798543145134002717645082091815992031342776951697058679241903604246474030530762560050930955658059435226081001309397592884249868478475281459753174939098338446219519424384297568072435189350025892759435006898632184911537015729527823030433283024874815676072324813169848248525234761329194645225692521 j.val
  caps := ![cap_adv350B3Span14_81_1,cap_adv350B3Span14_82_1,cap_adv350B3Span14_82_2,cap_adv350B3Span14_81_2,cap_adv350B3Span14_81_4,cap_adv350B3Span14_81_0,cap_adv350B3Span14_82_6,cap_adv350B3Span14_82_7,cap_adv350B3Span14_82_8]
  extra := asRow 0 0

private def leaf_adv350B3Span14_82_0 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 4322400719233826205129728346751858108783568741952917579082883768171302202994747081903311750567135698177191408847506273223679834768299259228250159244072039747167357524164620793819876861529225729296567006412526775715964159740178390276323276593426560 (-1244599830097404639/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_1 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 4279409399444980647170674901306000739908099892278280248871367327580107386034148794393606556919465232734528683417254806789382550775372372128561835381027930135448706449716352372487958725826391174711450843950396675325354727115475632730299874350252160 (-12322208203797459/2500000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_2 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3955787216779080748655934047987245183069834305563569072625459872886769548164664826281277427355389734985438027456706524965047873953477460227104941248465747520377330451751470155250890781201006767070444975857959637621736051412829994716130869011771520 (-2278072925216212251/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_3 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3518376201317890088852785947626082591144744285672811110380321392807908766764848282889332158385582114776689542251569589917404376367046131484416253268376755266287206496466503892914980725193064568236237746608185972964202490133704362229431469673099394 (-2026175161722692661/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_4 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 4098770648422166614192565338045543047788165276216576306142963394321827529318120034512850343269973188028407897662337794354542607491597523988445157120231731368319290147165942172038052631326539703988258720843925951195257686940087696395947269751648386 (-590103685981478427/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_5 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 4299690503952692386467112722754429618012636842031325145788715334904296749449407644480075661675536133201739802510871068251457179490717875801801720944880869218557660511040705424039786553306704734041957031319147497653804480840219646535944727583649922 (-2476121179189445529/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_6 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 4234888265235485501978697744547750122338729258890911573485858260689124553909270882361079860158557314720608508340607141186308765674709299175361767301876514569682612468654613203928546455005139399082440276176980436170786542334210800889861450661077122 (-2438802672495756579/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_7 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 3720081658345720388115262316876160212254390700428502980890374681538127310565722851820680013542967104340161954212509207770552673248753019539248147999599359468278985799963579666709285067357641380409414326519917627127222976190064816078335489008558210 (-305482986866258371149/62500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_82_8 : ReplayLeaf 47 9 := (decodeReplayLeaf 16 4213211279628271634567845303600400941712229109664674749543466274647251288522465832936053110429652660513384067220970232199317263280395392997985088627181138392714445717656927510793150298583575302152897436225275551156719727930800243134275665565237376 (-1213159630684123763193/250000000000000000000:ℚ) true)

private def tree_adv350B3Span14_82 : ChartTree 47 9 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.leaf leaf_adv350B3Span14_82_0)
                (.leaf leaf_adv350B3Span14_82_1))
              (.leaf leaf_adv350B3Span14_82_2))
            (.leaf leaf_adv350B3Span14_82_3))
          (.leaf leaf_adv350B3Span14_82_4))
        (.leaf leaf_adv350B3Span14_82_5))
      (.split 1 false
        (.leaf leaf_adv350B3Span14_82_6)
        (.leaf leaf_adv350B3Span14_82_7)))
    (.leaf leaf_adv350B3Span14_82_8)

private theorem support_adv350B3Span14_82 : ∀ j, ((model_adv350B3Span14_82.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_82_0_valid : leaf_adv350B3Span14_82_0.Valid model_adv350B3Span14_82 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_adv350B3Span14_82_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_1_valid : leaf_adv350B3Span14_82_1.Valid model_adv350B3Span14_82 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B3Span14_82_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_2_valid : leaf_adv350B3Span14_82_2.Valid model_adv350B3Span14_82 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B3Span14_82_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_3_valid : leaf_adv350B3Span14_82_3.Valid model_adv350B3Span14_82 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B3Span14_82_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_4_valid : leaf_adv350B3Span14_82_4.Valid model_adv350B3Span14_82 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_82_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_5_valid : leaf_adv350B3Span14_82_5.Valid model_adv350B3Span14_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_82_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_6_valid : leaf_adv350B3Span14_82_6.Valid model_adv350B3Span14_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350B3Span14_82_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_7_valid : leaf_adv350B3Span14_82_7.Valid model_adv350B3Span14_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350B3Span14_82_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_82_8_valid : leaf_adv350B3Span14_82_8.Valid model_adv350B3Span14_82 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_82) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_82_8 (by decide +kernel)

private theorem valid_adv350B3Span14_82 : tree_adv350B3Span14_82.Valid model_adv350B3Span14_82 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_82_0_valid,leaf_adv350B3Span14_82_1_valid⟩,leaf_adv350B3Span14_82_2_valid⟩,leaf_adv350B3Span14_82_3_valid⟩,leaf_adv350B3Span14_82_4_valid⟩,leaf_adv350B3Span14_82_5_valid⟩,⟨leaf_adv350B3Span14_82_6_valid,leaf_adv350B3Span14_82_7_valid⟩⟩,leaf_adv350B3Span14_82_8_valid⟩

theorem middlePrimal_replay_adv350B3Span14_82 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_82.orders model_adv350B3Span14_82.signs := by
    simpa only [model_adv350B3Span14_82,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_82.orders model_adv350B3Span14_82.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_82.orders model_adv350B3Span14_82.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_82.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_81_1_valid
    · exact cap_adv350B3Span14_82_1_valid
    · exact cap_adv350B3Span14_82_2_valid
    · exact cap_adv350B3Span14_81_2_valid
    · exact cap_adv350B3Span14_81_4_valid
    · exact cap_adv350B3Span14_81_0_valid
    · exact cap_adv350B3Span14_82_6_valid
    · exact cap_adv350B3Span14_82_7_valid
    · exact cap_adv350B3Span14_82_8_valid
  have hExtra : model_adv350B3Span14_82.extra.eval (chartPoint p X)≤model_adv350B3Span14_82.extra.bound := by
    simp only [model_adv350B3Span14_82,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_82.signs i (model_adv350B3Span14_82.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_82 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_82,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_82 valid_adv350B3Span14_82
private def model_adv350B3Span14_83 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 33624492960489914933867314999980653232970293645299465219932160000288079002775832363873129854259328170662474304836401633070927474674947446108559077883727776821447173955146279538837572049108188591383323563061201960247531473772845390298382893837762487276629382755009384195680838694924576185088333502606069836170268710711736191773995301192106271482414825216347605625765450229039143319137245096158358357745054554084548221800197612274133831624988 j.val
  caps := ![cap_adv350B3Span14_81_0,cap_adv350B3Span14_81_1,cap_adv350B3Span14_81_2,cap_adv350B3Span14_81_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_83_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4301084613860860269291197174190519442045102088234326013199966964511012578468687334353575285399035499445534288999888216332149633659378694768853645165417497912591941728887330567145200926435886110076549467146686899764504523266207248861371101264011392 (-49538481128281887/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_83_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4127737414761195252157511806982474475717820548158502776741851089491308508109860516639789546235720599344209659615806246573055430520582743305753266804456572960993321108472370644054593582019771225324886187674189844963318981391616810312985197108482178 (-2377096244976709479/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_83_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3981224597869400107687114241061919721148588207989816340046519562640158426847364824533222924969224956135862256193330156685831845544190778052272799562870394775525410580228205637342677608057077125326083612730033399963774465878240248546292106994253954 (-1146360968851431009/250000000000000000:ℚ) true)

private def tree_adv350B3Span14_83 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_83_0)
      (.leaf leaf_adv350B3Span14_83_1))
    (.leaf leaf_adv350B3Span14_83_2)

private theorem support_adv350B3Span14_83 : ∀ j, ((model_adv350B3Span14_83.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_83_0_valid : leaf_adv350B3Span14_83_0.Valid model_adv350B3Span14_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_83_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_83_1_valid : leaf_adv350B3Span14_83_1.Valid model_adv350B3Span14_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_83_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_83_2_valid : leaf_adv350B3Span14_83_2.Valid model_adv350B3Span14_83 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_83) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_83_2 (by decide +kernel)

private theorem valid_adv350B3Span14_83 : tree_adv350B3Span14_83.Valid model_adv350B3Span14_83 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_83_0_valid,leaf_adv350B3Span14_83_1_valid⟩,leaf_adv350B3Span14_83_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_83 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_83.orders model_adv350B3Span14_83.signs := by
    simpa only [model_adv350B3Span14_83,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_83.orders model_adv350B3Span14_83.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_83.orders model_adv350B3Span14_83.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_83.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_81_0_valid
    · exact cap_adv350B3Span14_81_1_valid
    · exact cap_adv350B3Span14_81_2_valid
    · exact cap_adv350B3Span14_81_4_valid
  have hExtra : model_adv350B3Span14_83.extra.eval (chartPoint p X)≤model_adv350B3Span14_83.extra.bound := by
    simp only [model_adv350B3Span14_83,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_83.signs i (model_adv350B3Span14_83.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_83 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_83,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_83 valid_adv350B3Span14_83
private def model_adv350B3Span14_84 : ChartReplay 64 17 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 56093926492497933709664397487121567610508428703869534249549846770958246495399133433191988945644011405566627853939525043095310559948420137987797395675308591377837755936733863124140409128099117500890535119653993980936901075407188140289724026479257289654114873055605492226742763244741923400884329074622871801652951354540499750784368117566096244580393981999973776898424026811492815326796746555604777187126689502704235330722792046022943494744348 j.val
  caps := ![cap_adv350B3Span14_81_0,cap_adv350B3Span14_82_7,cap_adv350B3Span14_82_8]
  extra := asRow 0 0

private def leaf_adv350B3Span14_84_0 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4308537292101515439575462796249133844528064571539425410054703896585165905602845750541708043032180304200100572023890345123826869913406707881280542960103559630323793206134245339928965491065646571518207348931052857716949101755395658791504685095649408 (-2481215921093497497/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_84_1 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 4100099849377339277955584861709352177098310552581756912846393893013099037999393797335934926858798626935760459744927037731330120625437283950284622114477789401081396956575593523534090414741627910067715872209131013330474604243314106752318654279336064 (-2460593336622812376477/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_84_2 : ReplayLeaf 17 3 := (decodeReplayLeaf 16 3425851796783709916771390160139106672988716025003551238799388741386134239421472547993094708169957514208082558147937486316857883760581365360072144659017401060904392907078174805038284404631963078667499827683641124978361379473672043606175700531519616 (-2468466095225716929/500000000000000000:ℚ) true)

private def tree_adv350B3Span14_84 : ChartTree 17 3 :=
  .split 1 false
    (.leaf leaf_adv350B3Span14_84_0)
    (.split 2 false
      (.leaf leaf_adv350B3Span14_84_1)
      (.leaf leaf_adv350B3Span14_84_2))

private theorem support_adv350B3Span14_84 : ∀ j, ((model_adv350B3Span14_84.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_84_0_valid : leaf_adv350B3Span14_84_0.Valid model_adv350B3Span14_84 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_84) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350B3Span14_84_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_84_1_valid : leaf_adv350B3Span14_84_1.Valid model_adv350B3Span14_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv350B3Span14_84_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_84_2_valid : leaf_adv350B3Span14_84_2.Valid model_adv350B3Span14_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) leaf_adv350B3Span14_84_2 (by decide +kernel)

private theorem valid_adv350B3Span14_84 : tree_adv350B3Span14_84.Valid model_adv350B3Span14_84 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B3Span14_84_0_valid,⟨leaf_adv350B3Span14_84_1_valid,leaf_adv350B3Span14_84_2_valid⟩⟩

theorem middlePrimal_replay_adv350B3Span14_84 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_84.orders model_adv350B3Span14_84.signs := by
    simpa only [model_adv350B3Span14_84,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_84.orders model_adv350B3Span14_84.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_84.orders model_adv350B3Span14_84.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_84.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_81_0_valid
    · exact cap_adv350B3Span14_82_7_valid
    · exact cap_adv350B3Span14_82_8_valid
  have hExtra : model_adv350B3Span14_84.extra.eval (chartPoint p X)≤model_adv350B3Span14_84.extra.bound := by
    simp only [model_adv350B3Span14_84,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_84.signs i (model_adv350B3Span14_84.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_84 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_84,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_84 valid_adv350B3Span14_84
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_81 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_82 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_83 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_84 p ha hb X h

#print axioms solution
