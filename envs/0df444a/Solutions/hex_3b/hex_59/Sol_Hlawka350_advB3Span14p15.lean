-- Prove2me | solution 1 for Hlawka350.advB3Span14p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:17:57.728131+00:00
-- url     : https://prove2.me/submissions/4008f5f5-46ac-480f-976b-190445aa5573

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
private def cap_adv350B3Span14_33_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_33_0_valid : cap_adv350B3Span14_33_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_33_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_33_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_33_1_valid : cap_adv350B3Span14_33_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_33_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_33_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_33_2_valid : cap_adv350B3Span14_33_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_33_2) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_33_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_33_3_valid : cap_adv350B3Span14_33_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_33_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_33 : ChartReplay 64 16 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 790554672757735857095609150851721863084821302716966834388410361578469369917043230728455332982774318618739837859457666361618141423873674857880867984167234320940799906380271998289410445370656776321338645005126803836018666168779198446907889005527203537809020436486580983284077958217556246774776876737595799733762351430773026760487715297475783449019386567922335001172415332632996135683182652134260626943964268884221669 j.val
  caps := ![cap_adv350B3Span14_33_0,cap_adv350B3Span14_33_1,cap_adv350B3Span14_33_2,cap_adv350B3Span14_33_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_33_0 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4318480942577616354436269813791092410562140933419694599226068314807173962019936307535096936274888176187305542852986618234469441226908902109820903124712103250492459177583949625919509835598673955327610690357402786515003098546961179294822536513998982 (-2486942298441287577/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_33_1 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4138837158286528064962432938043899008210467555507171139338690469825621844478048465707310566648167929262590735765447384990616047348598360031217379983416464104796926873087244710110756633863769457122308679596546183962442548539462745417557396274024705 (-2383488444014827027557/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_33_2 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4052320087770813556180833360297009534255831258608388257883904880896637758385563366928781944797884783802193983230433791196502950326421681909725286516804782979213384650133038544136459485014402447854941415541943175055695755688514858450018038324191366 (-46673292452316759/10000000000000000:ℚ) true)

private def tree_adv350B3Span14_33 : ChartTree 16 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_33_0)
      (.leaf leaf_adv350B3Span14_33_1))
    (.leaf leaf_adv350B3Span14_33_2)

private theorem support_adv350B3Span14_33 : ∀ j, ((model_adv350B3Span14_33.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_33_0_valid : leaf_adv350B3Span14_33_0.Valid model_adv350B3Span14_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_33_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_33_1_valid : leaf_adv350B3Span14_33_1.Valid model_adv350B3Span14_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_33_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_33_2_valid : leaf_adv350B3Span14_33_2.Valid model_adv350B3Span14_33 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_33) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_33_2 (by decide +kernel)

private theorem valid_adv350B3Span14_33 : tree_adv350B3Span14_33.Valid model_adv350B3Span14_33 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_33_0_valid,leaf_adv350B3Span14_33_1_valid⟩,leaf_adv350B3Span14_33_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_33 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_33.orders model_adv350B3Span14_33.signs := by
    simpa only [model_adv350B3Span14_33,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_33.orders model_adv350B3Span14_33.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_33.orders model_adv350B3Span14_33.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_33.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_33_0_valid
    · exact cap_adv350B3Span14_33_1_valid
    · exact cap_adv350B3Span14_33_2_valid
    · exact cap_adv350B3Span14_33_3_valid
  have hExtra : model_adv350B3Span14_33.extra.eval (chartPoint p X)≤model_adv350B3Span14_33.extra.bound := by
    simp only [model_adv350B3Span14_33,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_33.signs i (model_adv350B3Span14_33.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_33 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_33,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_33 valid_adv350B3Span14_33
private def cap_adv350B3Span14_34_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_34_1_valid : cap_adv350B3Span14_34_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_34_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_34_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_34_5_valid : cap_adv350B3Span14_34_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_34_5) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_34 : ChartReplay 64 17 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 74728963175526809401541592423632813666919033745426100955936231382763030596959243297596011942216468428983530188618698368503523079570724078207327687638136213632791704533116187352785831426007958170693147964051395722182266662220529266194815020479850256607616312584606045269472134347808329223426728486277854263303670802267281225421021656381071629424086644274399882354548547124195744584173661110076440026048831904440728576752824084180522013249645 j.val
  caps := ![cap_adv350B3Span14_33_0,cap_adv350B3Span14_34_1,cap_adv350B3Span14_33_2,cap_adv350B3Span14_33_3,cap_adv350B3Span14_33_1,cap_adv350B3Span14_34_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_34_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4320609002918166138313259742093436310447523453842580144157358140548153298869604249377318127282509332261723803783161234739590030756507990817156774991884948205935981944553542685781135358183538511057787419259057032116245166325386983750830630319173766 (-2488167809379603603/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_34_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4136015910961203191650222277260935316703532330152435331403314018574956712873234839186965789448757885052253617699165863466756140664704801738983996985147727126722105425435652631603293335486953509147357302656866621315204784459126506719201812498178180 (-2381863672612610571/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_34_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3964463501715101026188296514541948106835632445240776712942203168490343331160237797623629721903632295509418332391987650037480528684566371634462051487110088507511038711706421764680319140854517919419068625323328074056276365959499634744998460763779206 (-2283069461679121197/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_34_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4005777815874076877222499256895955018613135678316197885231481567673818849293211465946873439215716497591201274970928798261035047399972554406060120821695416101189123113316387483666789480710018226538820277516336053518904186783487754945712869496541312 (-288357719820802047/62500000000000000:ℚ) true)

private def tree_adv350B3Span14_34 : ChartTree 17 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350B3Span14_34_0)
        (.leaf leaf_adv350B3Span14_34_1))
      (.leaf leaf_adv350B3Span14_34_2))
    (.leaf leaf_adv350B3Span14_34_3)

private theorem support_adv350B3Span14_34 : ∀ j, ((model_adv350B3Span14_34.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_34_0_valid : leaf_adv350B3Span14_34_0.Valid model_adv350B3Span14_34 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_34) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_34_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_34_1_valid : leaf_adv350B3Span14_34_1.Valid model_adv350B3Span14_34 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_34) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_34_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_34_2_valid : leaf_adv350B3Span14_34_2.Valid model_adv350B3Span14_34 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_34) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_34_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_34_3_valid : leaf_adv350B3Span14_34_3.Valid model_adv350B3Span14_34 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_34) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B3Span14_34_3 (by decide +kernel)

private theorem valid_adv350B3Span14_34 : tree_adv350B3Span14_34.Valid model_adv350B3Span14_34 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_34_0_valid,leaf_adv350B3Span14_34_1_valid⟩,leaf_adv350B3Span14_34_2_valid⟩,leaf_adv350B3Span14_34_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_34 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_34.orders model_adv350B3Span14_34.signs := by
    simpa only [model_adv350B3Span14_34,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_34.orders model_adv350B3Span14_34.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_34.orders model_adv350B3Span14_34.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_34.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_33_0_valid
    · exact cap_adv350B3Span14_34_1_valid
    · exact cap_adv350B3Span14_33_2_valid
    · exact cap_adv350B3Span14_33_3_valid
    · exact cap_adv350B3Span14_33_1_valid
    · exact cap_adv350B3Span14_34_5_valid
  have hExtra : model_adv350B3Span14_34.extra.eval (chartPoint p X)≤model_adv350B3Span14_34.extra.bound := by
    simp only [model_adv350B3Span14_34,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_34.signs i (model_adv350B3Span14_34.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_34 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_34,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_34 valid_adv350B3Span14_34
private def cap_adv350B3Span14_35_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_35_3_valid : cap_adv350B3Span14_35_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_35_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_35 : ChartReplay 64 33 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 103460032251428714089646560759198148101031466071327321997036274279168197609060183458515370380217631641317507522162182271575350489538080202116777571594105004234662033164875586164692808040923869176316116424368131216161157635302307891192778605141484411489804013965604148132655858306502983148779058146465987411535755507205659606526970552287918324057461211539724856923591562416094937408924236302043173177519054010295508463433880969768736519696566955714547742386735898016188510361755936199782186852218018105228265314429629292317087837999122995247233440158626254797379851579250901015241950837903663812689896620759913387245545462579221936185770881879146659251781459010609477092111837289775869967881688738301276734528170722911930260632851184013292883324993391108873868372809745610540128464428257630772565792240265802877507284426593740798324940714879871278562260581 j.val
  caps := ![cap_adv350B3Span14_33_1,cap_adv350B3Span14_33_0,cap_adv350B3Span14_33_2,cap_adv350B3Span14_35_3,cap_adv350B3Span14_33_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_35_0 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 4321639289288840072902196871118969609591168997315183566650096980314719788513454157914150227158642230859653025088978136313632711137547359552005088056370788030568156953440524446691113656821728125504230683683257274191639529241254773211376553906573442 (-124438055767444983/25000000000000000:ℚ) true)
private def leaf_adv350B3Span14_35_1 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 4166786922189884522990881653902249115278066326147934547247098728969085921066880692603926080845436221614851248037329557904156933421255291090191597587694305671617488386034716430201904150516878943775923697806283535562050136280525900816057260170686594 (-47991684278733531/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_35_2 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 4073331313811994351777906017709340049802003527861156506873584215842138056672188817864487403041579088650870801372820139702508218419617777866691006571150781577697913857337966475970647131938872284950545732776381738370091820790450510739532162962964608 (-48966806490911433/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_35_3 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 4199928855347287994270480413145925601948529230247215052129977102055400712603001687183657892919068952090799972073214968261832478848386117632474067987245391832931992216037117875149152131235677254411424063747428365534808517815777550230460901569499264 (-6046675294965771/1250000000000000:ℚ) true)
private def leaf_adv350B3Span14_35_4 : ReplayLeaf 33 5 := (decodeReplayLeaf 16 4295099107170889479249527939788518351969552666629695079054799800267768558834145429871661549924973903406185993491698890855270235985793459731298885014361652812413875285251000627896341110488025262564429241458562759805094606359678137987526996293742722 (-618369276024354711/125000000000000000:ℚ) true)

private def tree_adv350B3Span14_35 : ChartTree 33 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B3Span14_35_0)
          (.leaf leaf_adv350B3Span14_35_1))
        (.leaf leaf_adv350B3Span14_35_2))
      (.leaf leaf_adv350B3Span14_35_3))
    (.leaf leaf_adv350B3Span14_35_4)

private theorem support_adv350B3Span14_35 : ∀ j, ((model_adv350B3Span14_35.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_35_0_valid : leaf_adv350B3Span14_35_0.Valid model_adv350B3Span14_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B3Span14_35_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_35_1_valid : leaf_adv350B3Span14_35_1.Valid model_adv350B3Span14_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_35_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_35_2_valid : leaf_adv350B3Span14_35_2.Valid model_adv350B3Span14_35 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_35) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_35_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_35_3_valid : leaf_adv350B3Span14_35_3.Valid model_adv350B3Span14_35 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_35) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_35_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_35_4_valid : leaf_adv350B3Span14_35_4.Valid model_adv350B3Span14_35 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_35) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_35_4 (by decide +kernel)

private theorem valid_adv350B3Span14_35 : tree_adv350B3Span14_35.Valid model_adv350B3Span14_35 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_35_0_valid,leaf_adv350B3Span14_35_1_valid⟩,leaf_adv350B3Span14_35_2_valid⟩,leaf_adv350B3Span14_35_3_valid⟩,leaf_adv350B3Span14_35_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_35 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_35.orders model_adv350B3Span14_35.signs := by
    simpa only [model_adv350B3Span14_35,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_35.orders model_adv350B3Span14_35.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_35.orders model_adv350B3Span14_35.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_35.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_33_1_valid
    · exact cap_adv350B3Span14_33_0_valid
    · exact cap_adv350B3Span14_33_2_valid
    · exact cap_adv350B3Span14_35_3_valid
    · exact cap_adv350B3Span14_33_3_valid
  have hExtra : model_adv350B3Span14_35.extra.eval (chartPoint p X)≤model_adv350B3Span14_35.extra.bound := by
    simp only [model_adv350B3Span14_35,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_35.signs i (model_adv350B3Span14_35.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_35 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_35,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_35 valid_adv350B3Span14_35
private def cap_adv350B3Span14_36_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_36_1_valid : cap_adv350B3Span14_36_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_36_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_36_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_36_2_valid : cap_adv350B3Span14_36_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_36_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_36_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(21583/3125000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_36_3_valid : cap_adv350B3Span14_36_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_36_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_36_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_36_4_valid : cap_adv350B3Span14_36_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_36_4) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_36_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_36_9_valid : cap_adv350B3Span14_36_9.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_36_9) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_36_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_36_10_valid : cap_adv350B3Span14_36_10.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_36_10) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_36 : ChartReplay 64 101 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 18786801730256472236543706490732044658585862521622444421078833435505342367349743261824787265842014410816775723175322079448489870476135825054190365693234899618485552955844452596942237709385685996328934621611278956564277616859077893826756181782255602676426545650436107944787367747559658841826551432819110706936980260521711153032234519548773895701396935472940623103453076196118719232415112249630357406628400545786460031448452868745802174735454683583490624727404408708876108350525167915209395992761161491563735343398083478651087761134926174897335204028638723089426093960045388683283651690175410045696802821542899024958245037274233406373904754529128997736475977893973572261679432600608178052994464093571934186264114381396003057385673933540059321213523157636820064117320362485706317763373753288709056521817695233389776994296991332372924813832100926169715801571252519307639020800302459272508179674021696111460018195354723505920322006775619581345225883494618519685961603790870155046223442606216955353478921003994936553126034801722564911701115069577300016153753891210945415102675469066215926669974679112201162271587567261495400615922700094549539318014038389817794937146268729391774152295769396374241827846910688000746610358094052094718507035299215474070911249937101436050906528196120870902013871697706131901592040332652226284961169200011493057816214835563740441279857643679738113289405479754623270497681939893035032521788944951747572831305168995346957004299567891266969457263494139088682990968399271134311561217163469489359273904141163248204449801059741114795360834724158086314772198585688864301948464880967365232092176070209746083500187020120684012209565588713550816255941454740097113168006635645281404933807341214513934097215061899508390293620598882886627661171658440936589451703896197353181546144621619535332341382964616893381091294587054889349103969143092855968343772860951118018529796158455166394375898221886016464893873363948199770771361838096379270601588582025260019572448777588083002279672852859665339676157642259179784727077975781477423706457383385096499249033123874687204732841958307756685246316044156044116655903362069347220231269956926050573689153961635209351304814756112954842987544989471395782561243479154327362054093056824701515538995180661190570475671777277573793351259680565866096086539332125386918777094690309481098320770957097223293848981187865106057363363406055746041349887140142406557118898804067914719968560555486932628010271251047405860883013893411350707280223124691661862751576344261089115428067714303059799701829094895748061143528259154172929593759527507585315425704238741205545098600637530837018507 j.val
  caps := ![cap_adv350B3Span14_33_0,cap_adv350B3Span14_36_1,cap_adv350B3Span14_36_2,cap_adv350B3Span14_36_3,cap_adv350B3Span14_36_4,cap_adv350B3Span14_33_2,cap_adv350B3Span14_33_3,cap_adv350B3Span14_33_1,cap_adv350B3Span14_35_3,cap_adv350B3Span14_36_9,cap_adv350B3Span14_36_10,cap_adv350B3Span14_34_1,cap_adv350B3Span14_34_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_36_0 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4322201746725026058844393917732704040712777377217301154541772163913290876250918530603668176614883841807022342879894607769917757031142027639844651214941493365624226426279557268478087270858844154586787535424692001982370787394906514459655386384523392 (-2489085074065830759/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_1 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4265614605976852354467831849562267692946322189919956671861786271397745943823891144962907449910548568899410833690619615475155469032986192519179762222239485847691828680934806906017657588208311671104830050489184235327157540502174167970582721695469696 (-1965197969556927/400000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_2 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4290558345623686617218310529119344807959591853682759018218959610050882218380661610877253673753222117585286946720845834980269447121090752191586557846036779907098175146067326802122679025314096933330228287619655177973426674673798744566070105233801344 (-49417242399952047/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_3 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3935197742650779073502377050605069289597231145327641460429224778707070592724853206304150516651007952090547573575344486389006101743836189719129361210747424539129353372203055136484953990807793830596032415634052483382409613460295976003445989076553856 (-9064863130702713/2000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_4 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3528482540927380312988161883028930339843652853219182838204733209514323385430309225957292442344286159010749641342271655632194714258011389893650417710363043139083085358738662849679349241791607362041871239323951511115182919240665274876697282188669058 (-10159976043216849/2500000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_5 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4298168373376799103968027792234643574230094331573480049012172422540460152100254155640981543849131733854768355463506574353574085058754273480449692801504736919249058503933662875052444966987218610723488291503134666919999479356705386158710288257097858 (-2475244607518751679/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_6 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4192523530427878826585246161087680262630101374760652256679727941556554009908929538513353134927072473168306612916337247741921143334072637903020395973315868883659122147132302083554552979948293131214429883021660382657884488589035589401328790206484610 (-2414405545338005589/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_7 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4322509907970164332779525932722209995576433147663727066008681484566700587727055464280813008641443946021074615667002904650071148754652766461121957034142776885704314330359423429322981310602235459519582538332929839355230216044726215505019501042581632 (-49785249934472313/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_8 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4252622839403121028899250994034586474459137650370577354149913542591382648884431161182336018371888456635024734858864707603359258328243379569566972166768167131306132438536079136982911514302181940520677466172548872876163941184457331907046506917314690 (-2449015675964038029/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_9 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4017708326275725286210332240982358426399298228555414245144584603567086736279427486960703396796475964410083739299471648124657449442551716839276318858889970397724203579530861505095771849791722888661984378604513420119916441173319138919433560786145543 (-599779083713988046137/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_10 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3277601831897491932740056663456624744240272854719750024064713186815216266952855510257820974021180690737943813848128352177374489503454769627350721836501672502422480980661701455136416378576388718278148376346992961483363486125739179480065401242026506 (-1203507458329549233/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_11 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4251345992780018680684035184675046696599382121804934392803356605640475029729661897828324953364808495258732072270922918426433662619134213096522287824906661163614596028550851095583750240385733748550992249222364243869103231965487249238814786672812162 (-9793121548610253/2000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_12 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4017455098008863954508518700120555431657711543748110368893530185762486683734164157758432192870933480225124727141564098381297726435647493292904188181897300440457635023746545689922575231178174514931586170614263134343765672079423124464251826484363394 (-9599307989489109/2000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_13 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3713841386619938001847384177985232271763527753155738829935146522804359469909112175835313033767680767723485855963636326510280876771978661012080404565914356556813829878237647504895679400183317492884728820899984534801186406194310354492888460387430530 (-47849585254186383/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_14 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4261124219194934930265818754993748595094728401106094061848498714174212672714033923681608352331906020403000955972416539762282643195903823499123922802472230419729827628664128047936759859706812894818876239632459309840127182704545302587358270374101120 (-2453911524943948371/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_15 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3377639551928576043786089375810011286585532175383967011884207618803940429971942062461046047618417348861838921725130716738592715417452660550112864486512331103330956017221112633242001924059954124819050925152277498440968606516595333760890848452051461 (-2403913149247163313/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_36_16 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 2686135329155938136583562172276299009702055852104116390273543408042022155274579180887148139603927793251000469527622025648845436938580601355050439119010207774132278002620297798794821882778852225853428115411282962621758477078289347321887233736737290 (-19032884818288396593/3906250000000000000:ℚ) true)

private def tree_adv350B3Span14_36 : ChartTree 101 13 :=
  .split 2 true
    (.split 1 true
      (.split 1 false
        (.split 2 false
          (.split 2 false
            (.split 0 true
              (.split 0 false
                (.split 1 false
                  (.split 2 true
                    (.leaf leaf_adv350B3Span14_36_0)
                    (.leaf leaf_adv350B3Span14_36_1))
                  (.leaf leaf_adv350B3Span14_36_2))
                (.leaf leaf_adv350B3Span14_36_3))
              (.leaf leaf_adv350B3Span14_36_4))
            (.leaf leaf_adv350B3Span14_36_5))
          (.leaf leaf_adv350B3Span14_36_6))
        (.leaf leaf_adv350B3Span14_36_7))
      (.split 1 false
        (.leaf leaf_adv350B3Span14_36_8)
        (.split 2 false
          (.leaf leaf_adv350B3Span14_36_9)
          (.leaf leaf_adv350B3Span14_36_10))))
    (.split 1 false
      (.split 2 false
        (.leaf leaf_adv350B3Span14_36_11)
        (.split 1 true
          (.leaf leaf_adv350B3Span14_36_12)
          (.leaf leaf_adv350B3Span14_36_13)))
      (.split 2 false
        (.leaf leaf_adv350B3Span14_36_14)
        (.split 1 true
          (.leaf leaf_adv350B3Span14_36_15)
          (.leaf leaf_adv350B3Span14_36_16))))

private theorem support_adv350B3Span14_36 : ∀ j, ((model_adv350B3Span14_36.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_36_0_valid : leaf_adv350B3Span14_36_0.Valid model_adv350B3Span14_36 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B3Span14_36_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_1_valid : leaf_adv350B3Span14_36_1.Valid model_adv350B3Span14_36 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_36_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_2_valid : leaf_adv350B3Span14_36_2.Valid model_adv350B3Span14_36 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B3Span14_36_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_3_valid : leaf_adv350B3Span14_36_3.Valid model_adv350B3Span14_36 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B3Span14_36_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_4_valid : leaf_adv350B3Span14_36_4.Valid model_adv350B3Span14_36 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B3Span14_36_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_5_valid : leaf_adv350B3Span14_36_5.Valid model_adv350B3Span14_36 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 2 false true) leaf_adv350B3Span14_36_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_6_valid : leaf_adv350B3Span14_36_6.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_36_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_7_valid : leaf_adv350B3Span14_36_7.Valid model_adv350B3Span14_36 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_36_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_8_valid : leaf_adv350B3Span14_36_8.Valid model_adv350B3Span14_36 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 1 false false) leaf_adv350B3Span14_36_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_9_valid : leaf_adv350B3Span14_36_9.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false) leaf_adv350B3Span14_36_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_10_valid : leaf_adv350B3Span14_36_10.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true) leaf_adv350B3Span14_36_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_11_valid : leaf_adv350B3Span14_36_11.Valid model_adv350B3Span14_36 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_adv350B3Span14_36_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_12_valid : leaf_adv350B3Span14_36_12.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_adv350B3Span14_36_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_13_valid : leaf_adv350B3Span14_36_13.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_adv350B3Span14_36_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_14_valid : leaf_adv350B3Span14_36_14.Valid model_adv350B3Span14_36 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_adv350B3Span14_36_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_15_valid : leaf_adv350B3Span14_36_15.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350B3Span14_36_15 (by decide +kernel)
private theorem leaf_adv350B3Span14_36_16_valid : leaf_adv350B3Span14_36_16.Valid model_adv350B3Span14_36 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv350B3Span14_36_16 (by decide +kernel)

private theorem valid_adv350B3Span14_36 : tree_adv350B3Span14_36.Valid model_adv350B3Span14_36 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_36_0_valid,leaf_adv350B3Span14_36_1_valid⟩,leaf_adv350B3Span14_36_2_valid⟩,leaf_adv350B3Span14_36_3_valid⟩,leaf_adv350B3Span14_36_4_valid⟩,leaf_adv350B3Span14_36_5_valid⟩,leaf_adv350B3Span14_36_6_valid⟩,leaf_adv350B3Span14_36_7_valid⟩,⟨leaf_adv350B3Span14_36_8_valid,⟨leaf_adv350B3Span14_36_9_valid,leaf_adv350B3Span14_36_10_valid⟩⟩⟩,⟨⟨leaf_adv350B3Span14_36_11_valid,⟨leaf_adv350B3Span14_36_12_valid,leaf_adv350B3Span14_36_13_valid⟩⟩,⟨leaf_adv350B3Span14_36_14_valid,⟨leaf_adv350B3Span14_36_15_valid,leaf_adv350B3Span14_36_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_36 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_36.orders model_adv350B3Span14_36.signs := by
    simpa only [model_adv350B3Span14_36,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_36.orders model_adv350B3Span14_36.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_36.orders model_adv350B3Span14_36.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_36.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_33_0_valid
    · exact cap_adv350B3Span14_36_1_valid
    · exact cap_adv350B3Span14_36_2_valid
    · exact cap_adv350B3Span14_36_3_valid
    · exact cap_adv350B3Span14_36_4_valid
    · exact cap_adv350B3Span14_33_2_valid
    · exact cap_adv350B3Span14_33_3_valid
    · exact cap_adv350B3Span14_33_1_valid
    · exact cap_adv350B3Span14_35_3_valid
    · exact cap_adv350B3Span14_36_9_valid
    · exact cap_adv350B3Span14_36_10_valid
    · exact cap_adv350B3Span14_34_1_valid
    · exact cap_adv350B3Span14_34_5_valid
  have hExtra : model_adv350B3Span14_36.extra.eval (chartPoint p X)≤model_adv350B3Span14_36.extra.bound := by
    simp only [model_adv350B3Span14_36,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_36.signs i (model_adv350B3Span14_36.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_36 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_36,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_36 valid_adv350B3Span14_36
private def model_adv350B3Span14_37 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 181199826049389644432108266215829516008912900434508978977990920254625084507688800338765028706969978312177195994419868824692717944163181611673824304969372550705835194154353432208087608859905752410187067968616322077765313157399995179690773306253214773092435601576081754569960449549408830701419170162818304600019534764487895930151270713188897821564606060045688025485156749834937236866514378192822552506256369851529506060105252158308736902945606582580946589464697232362134422047905765459065659111 j.val
  caps := ![cap_adv350B3Span14_33_0,cap_adv350B3Span14_33_1,cap_adv350B3Span14_33_2,cap_adv350B3Span14_33_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_37_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4314093936066340285255169807452193954850142331950909413412721317018231516799513374559385594120229062299289561151210576056659755528366492628373005023845651540030754378333425449281117680289737169366414343145374411308832141789950879933815663467463168 (-24844158625130883/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_37_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4121333959010325584984648164717263425089041685535384743038945837332968467181407455311692153961749982128798176678948077144149449566040262943133858669002453311667784330978060449000754848758817376777201529952566926086633533907923111085351785158885633 (-148338037865634852819/31250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_37_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4155031603448688368551024920908868920340851914747141884180302452064196975782135385656856552344929693766497665772592733826635856716307766738289559943410023971303541049649022325232215643112808532357052360998801399875654594437072459737408625562321026 (-598203629115792403401/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_37 : ChartTree 19 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_37_0)
      (.leaf leaf_adv350B3Span14_37_1))
    (.leaf leaf_adv350B3Span14_37_2)

private theorem support_adv350B3Span14_37 : ∀ j, ((model_adv350B3Span14_37.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_37_0_valid : leaf_adv350B3Span14_37_0.Valid model_adv350B3Span14_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_37_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_37_1_valid : leaf_adv350B3Span14_37_1.Valid model_adv350B3Span14_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_37_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_37_2_valid : leaf_adv350B3Span14_37_2.Valid model_adv350B3Span14_37 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_37) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_37_2 (by decide +kernel)

private theorem valid_adv350B3Span14_37 : tree_adv350B3Span14_37.Valid model_adv350B3Span14_37 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_37_0_valid,leaf_adv350B3Span14_37_1_valid⟩,leaf_adv350B3Span14_37_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_37 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_37.orders model_adv350B3Span14_37.signs := by
    simpa only [model_adv350B3Span14_37,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_37.orders model_adv350B3Span14_37.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_37.orders model_adv350B3Span14_37.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_37.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_33_0_valid
    · exact cap_adv350B3Span14_33_1_valid
    · exact cap_adv350B3Span14_33_2_valid
    · exact cap_adv350B3Span14_33_3_valid
  have hExtra : model_adv350B3Span14_37.extra.eval (chartPoint p X)≤model_adv350B3Span14_37.extra.bound := by
    simp only [model_adv350B3Span14_37,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_37.signs i (model_adv350B3Span14_37.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_37 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_37,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_37 valid_adv350B3Span14_37
private def model_adv350B3Span14_38 : ChartReplay 64 18 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1542754871046953417098722872027535212853057752917072022414162158330147474067174397961885554652284806343485133168466824226916896636012720411660800954010926301308550282233047713471734373290906428769751488724480723516551606023586524206733672636165738246589085740535027028720013983077903804295262238576637874515511666831337130632765829137623400731486675682704354079774118568207883072944629325339677969516141004217151817034250473134389634628905794387454511191306720075495 j.val
  caps := ![cap_adv350B3Span14_33_0,cap_adv350B3Span14_33_1,cap_adv350B3Span14_36_9,cap_adv350B3Span14_34_1,cap_adv350B3Span14_34_5]
  extra := asRow 0 0

private def leaf_adv350B3Span14_38_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4319168451331350758152232955817671886765156701193953833771398043730844774683458876510494443792234472121364545226688753768427479449729622528874714768479141663902762474924628190753198954017909271969519648665024704196368881643335566576775773798564352 (-310917276565813701/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_38_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3917581317363875439784576409264797088106614023179647241804355860514638826559370392096415106121638825436635738792605970095144976402121502520631078623889070932858487431524328677626461187507494632485308657398594285851175151284487219173105401138864256 (-564017703022597533/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_38_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4089199286736258131866023478103197885383769759378906575870722699635953789520092967887019754676018131346483654557605917416557019618734752384831196737453526892752746052767086906708055588610082094534577229326373945748671836996012138535934782667243654 (-2354902798683720597/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_38_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4099049324540984680840768616259525980542398399020777646960132068833317528195303894678956559264106322301648823221662472478406301218921764884981655470971330726779486404312301331519509415923421645230623365674188237047006213530922990396363017581043840 (-23605752366594207/5000000000000000:ℚ) true)
private def leaf_adv350B3Span14_38_4 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4257065742629135341823970494789211551159127826162623041435948983386561127074313016547415047193945819416250801466381087182690423502800276183098484313032942934843604633108162666082874043521504458540942633783339245248381046379452458756280791396688000 (-490314859500446379/100000000000000000:ℚ) true)

private def tree_adv350B3Span14_38 : ChartTree 18 5 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B3Span14_38_0)
          (.leaf leaf_adv350B3Span14_38_1))
        (.leaf leaf_adv350B3Span14_38_2))
      (.leaf leaf_adv350B3Span14_38_3))
    (.leaf leaf_adv350B3Span14_38_4)

private theorem support_adv350B3Span14_38 : ∀ j, ((model_adv350B3Span14_38.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_38_0_valid : leaf_adv350B3Span14_38_0.Valid model_adv350B3Span14_38 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B3Span14_38_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_38_1_valid : leaf_adv350B3Span14_38_1.Valid model_adv350B3Span14_38 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_38) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_38_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_38_2_valid : leaf_adv350B3Span14_38_2.Valid model_adv350B3Span14_38 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B3Span14_38_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_38_3_valid : leaf_adv350B3Span14_38_3.Valid model_adv350B3Span14_38 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_38) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_38_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_38_4_valid : leaf_adv350B3Span14_38_4.Valid model_adv350B3Span14_38 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_38) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B3Span14_38_4 (by decide +kernel)

private theorem valid_adv350B3Span14_38 : tree_adv350B3Span14_38.Valid model_adv350B3Span14_38 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_38_0_valid,leaf_adv350B3Span14_38_1_valid⟩,leaf_adv350B3Span14_38_2_valid⟩,leaf_adv350B3Span14_38_3_valid⟩,leaf_adv350B3Span14_38_4_valid⟩

theorem middlePrimal_replay_adv350B3Span14_38 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_38.orders model_adv350B3Span14_38.signs := by
    simpa only [model_adv350B3Span14_38,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_38.orders model_adv350B3Span14_38.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_38.orders model_adv350B3Span14_38.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_38.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_33_0_valid
    · exact cap_adv350B3Span14_33_1_valid
    · exact cap_adv350B3Span14_36_9_valid
    · exact cap_adv350B3Span14_34_1_valid
    · exact cap_adv350B3Span14_34_5_valid
  have hExtra : model_adv350B3Span14_38.extra.eval (chartPoint p X)≤model_adv350B3Span14_38.extra.bound := by
    simp only [model_adv350B3Span14_38,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_38.signs i (model_adv350B3Span14_38.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_38 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_38,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_38 valid_adv350B3Span14_38
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_33 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_34 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_35 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_36 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_37 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_38 p ha hb X h

#print axioms solution
