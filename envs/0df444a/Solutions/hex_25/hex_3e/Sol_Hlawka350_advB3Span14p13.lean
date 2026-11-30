-- Prove2me | solution 1 for Hlawka350.advB3Span14p13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:17:53.826282+00:00
-- url     : https://prove2.me/submissions/0499f307-9f2e-4428-98ed-899af48ce77d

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
private def cap_adv350B3Span14_21_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_21_0_valid : cap_adv350B3Span14_21_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_21_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_21_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_21_1_valid : cap_adv350B3Span14_21_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_21_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_21_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_21_2_valid : cap_adv350B3Span14_21_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_21_2) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_21_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_21_3_valid : cap_adv350B3Span14_21_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_21_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_21 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 72747699168072073631933903091858332744713028694690111359088933423957522605858740224355391625346041761537609610497704915304522691546604413714559041257083628241605187235272645491937491409568057821154103111738179039577183935018965620073571855200482548962975067577745005045057624948464699196478777117745543812935093591614790993932584399575302546899050861892288690848894927045384627618921772314301190072351876663102786763882694089089125081000220 j.val
  caps := ![cap_adv350B3Span14_21_0,cap_adv350B3Span14_21_1,cap_adv350B3Span14_21_2,cap_adv350B3Span14_21_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_21_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4301998444401341811059451770666450430910791531257484791857146538126572056637903927877251382530002378183065891661827096102650628105811986937935522568286167639692866497333528370714748767778236468770432695433130640358466196366496271046655778881044736 (-619362576170134581/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_21_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4132001167193188477637169703093000414565486748615635074799421604508296035706742328337940034183469087093199697952975724475760390920824216926741193221593736573947952222247788940086206879197399217057882349761671908282868150448260757400183474270298242 (-9518206666194411/2000000000000000:ℚ) true)
private def leaf_adv350B3Span14_21_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3939133199559678732536798392421688001978720687865314134504128414494121133217826651615426990676456519795351356783481540162608627042124813677907062648059554511287497058765271389270720367322734234445535948378656927192630850910315646425964383004270722 (-453696433070054631/100000000000000000:ℚ) true)

private def tree_adv350B3Span14_21 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B3Span14_21_0)
      (.leaf leaf_adv350B3Span14_21_1))
    (.leaf leaf_adv350B3Span14_21_2)

private theorem support_adv350B3Span14_21 : ∀ j, ((model_adv350B3Span14_21.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_21_0_valid : leaf_adv350B3Span14_21_0.Valid model_adv350B3Span14_21 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_21) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B3Span14_21_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_21_1_valid : leaf_adv350B3Span14_21_1.Valid model_adv350B3Span14_21 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_21) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_21_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_21_2_valid : leaf_adv350B3Span14_21_2.Valid model_adv350B3Span14_21 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_21) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_21_2 (by decide +kernel)

private theorem valid_adv350B3Span14_21 : tree_adv350B3Span14_21.Valid model_adv350B3Span14_21 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B3Span14_21_0_valid,leaf_adv350B3Span14_21_1_valid⟩,leaf_adv350B3Span14_21_2_valid⟩

theorem middlePrimal_replay_adv350B3Span14_21 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_21.orders model_adv350B3Span14_21.signs := by
    simpa only [model_adv350B3Span14_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_21.orders model_adv350B3Span14_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_21.orders model_adv350B3Span14_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_21.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_21_0_valid
    · exact cap_adv350B3Span14_21_1_valid
    · exact cap_adv350B3Span14_21_2_valid
    · exact cap_adv350B3Span14_21_3_valid
  have hExtra : model_adv350B3Span14_21.extra.eval (chartPoint p X)≤model_adv350B3Span14_21.extra.bound := by
    simp only [model_adv350B3Span14_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_21.signs i (model_adv350B3Span14_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_21 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_21 valid_adv350B3Span14_21
private def cap_adv350B3Span14_22_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_22_2_valid : cap_adv350B3Span14_22_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_22_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_22_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_22_4_valid : cap_adv350B3Span14_22_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_22_4) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_22 : ChartReplay 64 18 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 5628580597877760548349395387676789072423634552320784852213457493753410601206305481849536822009300463306330793839341131581573144493880862667710574935308027737566286516506091163629144781488649729280910055969642207145007835438827602273244808116034003574302430167502519950690008298793036215278766674433636211138520477217040604086866526706249240839551117451360393035625324814812600844973578475403130731238229066867549736515177470755424335653455336694370498080698075274983 j.val
  caps := ![cap_adv350B3Span14_21_0,cap_adv350B3Span14_21_1,cap_adv350B3Span14_22_2,cap_adv350B3Span14_21_2,cap_adv350B3Span14_22_4,cap_adv350B3Span14_21_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_22_0 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 4309090320548542911547738745128575861352300558756919064310079507882503132734491798156855256335289917504273937471979665866771350344369183154621302363025643257903296451105494331275120329073304303596789863789542883911593055325263826765704221156864128 (-2481534401789446671/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_22_1 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 4124729072327780104217047294127288732261024210545996025348333061091258561705059781388135544384598681690180430645283184858709378568050776897901028488050691779763136462542295403396197797247884962785354690444827202020119606707785605094156097033752706 (-296920474343733921/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_22_2 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 4049330915878893182646526822860293688501485671563566122069001312749149491766551654725396484544886126627865238288794049647779230099995071714243730155168213590749910720474573942744386626123607253553948349133059324417871018502806946798907372007497856 (-466388643822815691/100000000000000000:ℚ) true)
private def leaf_adv350B3Span14_22_3 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3923373998620851899103603716728478592470721831075319878335796020328104745204938089663854176712876331708971233934387273305453153761712021599780455984422835549370561592771576250220532615097962474807765962762230410068972836206490535734369326368637058 (-564851676853849137/125000000000000000:ℚ) true)

private def tree_adv350B3Span14_22 : ChartTree 18 6 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B3Span14_22_0)
        (.leaf leaf_adv350B3Span14_22_1))
      (.leaf leaf_adv350B3Span14_22_2))
    (.leaf leaf_adv350B3Span14_22_3)

private theorem support_adv350B3Span14_22 : ∀ j, ((model_adv350B3Span14_22.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_22_0_valid : leaf_adv350B3Span14_22_0.Valid model_adv350B3Span14_22 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B3Span14_22_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_22_1_valid : leaf_adv350B3Span14_22_1.Valid model_adv350B3Span14_22 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B3Span14_22_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_22_2_valid : leaf_adv350B3Span14_22_2.Valid model_adv350B3Span14_22 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_22) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B3Span14_22_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_22_3_valid : leaf_adv350B3Span14_22_3.Valid model_adv350B3Span14_22 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_22) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_22_3 (by decide +kernel)

private theorem valid_adv350B3Span14_22 : tree_adv350B3Span14_22.Valid model_adv350B3Span14_22 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_22_0_valid,leaf_adv350B3Span14_22_1_valid⟩,leaf_adv350B3Span14_22_2_valid⟩,leaf_adv350B3Span14_22_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_22 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_22.orders model_adv350B3Span14_22.signs := by
    simpa only [model_adv350B3Span14_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_22.orders model_adv350B3Span14_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_22.orders model_adv350B3Span14_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_22.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_21_0_valid
    · exact cap_adv350B3Span14_21_1_valid
    · exact cap_adv350B3Span14_22_2_valid
    · exact cap_adv350B3Span14_21_2_valid
    · exact cap_adv350B3Span14_22_4_valid
    · exact cap_adv350B3Span14_21_3_valid
  have hExtra : model_adv350B3Span14_22.extra.eval (chartPoint p X)≤model_adv350B3Span14_22.extra.bound := by
    simp only [model_adv350B3Span14_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_22.signs i (model_adv350B3Span14_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_22 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_22 valid_adv350B3Span14_22
private def cap_adv350B3Span14_23_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_23_3_valid : cap_adv350B3Span14_23_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_23_3) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_23_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_23_4_valid : cap_adv350B3Span14_23_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_23_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_23_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_23_6_valid : cap_adv350B3Span14_23_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_23_6) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_23 : ChartReplay 64 62 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 641458498135927562390415297407697568466023245970026517613656901166214728701948882943745921250693313614344185644463636701284242402974471508727588497398029433866357614214125951802449626666068346938839619700823560019662475308142573362313369880168072236333267449733783011352178862727683440179317851970242176006088605618327195822213228436356784435762005280863248151082512884264395305593900316797980330367305625347988370612169331040913821085616924790287718786208167963459637731437304953647375855880805884908281365497937869812490186650754773720478361770679277006110369505882265617178436225443666823204865413888479824536989865581080387617099463670740163151859231320427386304130778836216685867990619618687366160563296707511855354743109287675430859175823804353437003641598509111360996185990612439624913645150817696675546148901887080953251336000900460467101778987419119022323165608617435512753684962542254809993371613382010309943350436703654408396864958377769825703159228284145074920609210526250944626949492864537128324754229457656263288282469223091667910123510576710049257469092914012578688857567139015260451570156454775512699607239847451941978180571953635310820894392133684563455524626676386125448445841203298727102131166258985697483386288963529574675328503832718472133464201348904092293163868117954919933362505548214261070687118187672461011450866004058087138324823029723478411460988771342094441363819501920661922258499587135320270086537816844773642716837621918974514736291871846732474760891402144037895573759770632532237213101675364498597913903528236598636310895392675887853163919319648718807247393300093635766556 j.val
  caps := ![cap_adv350B3Span14_22_2,cap_adv350B3Span14_21_1,cap_adv350B3Span14_21_2,cap_adv350B3Span14_23_3,cap_adv350B3Span14_23_4,cap_adv350B3Span14_21_3,cap_adv350B3Span14_23_6,cap_adv350B3Span14_21_0,cap_adv350B3Span14_22_4]
  extra := asRow 0 0

private def leaf_adv350B3Span14_23_0 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4325144190422053759207351006930890907668048232691304131471258197770341475912562337795587487014335285569590729843583840503435469724566836322170157279750072153109447838990646421919416924710605468722885344426798899747357127474816278432229518626816256 (-2490779617400314461/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_1 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4133728026649715922756890085005341624783696311879245088005006249163992330042928722503248582033040831624415257337352046054967072845294678975269040515645157981784943736086457797291343697483422142739621039095278066018485600771014465998625177109823744 (-2380546127491087689/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_2 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4166610245854345032735324506999611155829538702725894661772215296326968456504627179363658691328966113692955196806788643160715561856294661069181401438869121237108242265833210019545398380010799979820510739872696736172502835476043464273219918565507328 (-1199741252975139939669/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_3 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4145782963242558159103469618854232537691356894722987005303477700364603207619144714524984270794635032186842540675721001337360753750496072831235816036175154380089406095860677962773324347056734138426046940070452102110490355310403902624106716175302912 (-2387488357030914771/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_4 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4158845186765668213834052627314016693937836071657815344728633880994314109804774266219190221456880348858002231343233621089279711396437042368670436597643227231095199324803342447044671446238078689906193825488272994358474392560722105797624634614427776 (-598752675180694719/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_5 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4270220849509540482110374168801760630163971632438246044359773371547217270625067101376829116020138343542833118510904733634198049072498207319608280026902552650802332026426942864435335845096380631446109769184634198655169244197348722156735617914417414 (-38424220642474885401/7812500000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_6 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4170182426211309183715408960060568206667964713493399900617304032632137827731619471463710516114692818424920875252800413534957166674609819904139902892318437406221977636345519100649834295378880323850764058912342799805203818575051000817091718882558208 (-1200769807152729741/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_7 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4127442980248893576467580014045432786125372867151504397558371820923759997431516417319874547659378394034024946565034040535393267776670498859528310103910781739490147855394520240497619530112724301620823051646029997088128211605828678016983166714953857 (-1243198678200618664017/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_8 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 4182594570421076360140920690616585353057616811643122222000734540188501495007406305762670535681918463367157520549823730009748230324718343983837820860784669247180642492330712802199927623300335522365151340883119588412401955936228809195779127296930056 (-481737520463732663757/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_9 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3706138918307363552149747787676120266551166223697070005991930698928098454146081390483383978560670927010977981050721496107032840248032290293397405924634719325906252931425723192522866915076275709398221178293518581289099930843714473383389010035019907 (-1190146937517109515321/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_23_10 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 2384010017566770332523224909239385786539418660384845486275616639480241656653130684426087199123677632520226528815445616554229002262195224280924749649650234227080470041596107861033453272059397436326870422871134025338402101089860056033307752120484102 (-608898520049544407469/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_23 : ChartTree 62 9 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B3Span14_23_0)
            (.leaf leaf_adv350B3Span14_23_1))
          (.leaf leaf_adv350B3Span14_23_2))
        (.leaf leaf_adv350B3Span14_23_3))
      (.split 0 true
        (.leaf leaf_adv350B3Span14_23_4)
        (.leaf leaf_adv350B3Span14_23_5)))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B3Span14_23_6)
        (.leaf leaf_adv350B3Span14_23_7))
      (.split 2 true
        (.leaf leaf_adv350B3Span14_23_8)
        (.split 0 true
          (.leaf leaf_adv350B3Span14_23_9)
          (.leaf leaf_adv350B3Span14_23_10))))

private theorem support_adv350B3Span14_23 : ∀ j, ((model_adv350B3Span14_23.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_23_0_valid : leaf_adv350B3Span14_23_0.Valid model_adv350B3Span14_23 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B3Span14_23_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_1_valid : leaf_adv350B3Span14_23_1.Valid model_adv350B3Span14_23 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_23_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_2_valid : leaf_adv350B3Span14_23_2.Valid model_adv350B3Span14_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B3Span14_23_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_3_valid : leaf_adv350B3Span14_23_3.Valid model_adv350B3Span14_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B3Span14_23_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_4_valid : leaf_adv350B3Span14_23_4.Valid model_adv350B3Span14_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350B3Span14_23_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_5_valid : leaf_adv350B3Span14_23_5.Valid model_adv350B3Span14_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true) leaf_adv350B3Span14_23_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_6_valid : leaf_adv350B3Span14_23_6.Valid model_adv350B3Span14_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B3Span14_23_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_7_valid : leaf_adv350B3Span14_23_7.Valid model_adv350B3Span14_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_adv350B3Span14_23_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_8_valid : leaf_adv350B3Span14_23_8.Valid model_adv350B3Span14_23 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B3Span14_23_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_9_valid : leaf_adv350B3Span14_23_9.Valid model_adv350B3Span14_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B3Span14_23_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_23_10_valid : leaf_adv350B3Span14_23_10.Valid model_adv350B3Span14_23 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B3Span14_23_10 (by decide +kernel)

private theorem valid_adv350B3Span14_23 : tree_adv350B3Span14_23.Valid model_adv350B3Span14_23 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B3Span14_23_0_valid,leaf_adv350B3Span14_23_1_valid⟩,leaf_adv350B3Span14_23_2_valid⟩,leaf_adv350B3Span14_23_3_valid⟩,⟨leaf_adv350B3Span14_23_4_valid,leaf_adv350B3Span14_23_5_valid⟩⟩,⟨⟨leaf_adv350B3Span14_23_6_valid,leaf_adv350B3Span14_23_7_valid⟩,⟨leaf_adv350B3Span14_23_8_valid,⟨leaf_adv350B3Span14_23_9_valid,leaf_adv350B3Span14_23_10_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_23 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_23.orders model_adv350B3Span14_23.signs := by
    simpa only [model_adv350B3Span14_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_23.orders model_adv350B3Span14_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_23.orders model_adv350B3Span14_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_23.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_22_2_valid
    · exact cap_adv350B3Span14_21_1_valid
    · exact cap_adv350B3Span14_21_2_valid
    · exact cap_adv350B3Span14_23_3_valid
    · exact cap_adv350B3Span14_23_4_valid
    · exact cap_adv350B3Span14_21_3_valid
    · exact cap_adv350B3Span14_23_6_valid
    · exact cap_adv350B3Span14_21_0_valid
    · exact cap_adv350B3Span14_22_4_valid
  have hExtra : model_adv350B3Span14_23.extra.eval (chartPoint p X)≤model_adv350B3Span14_23.extra.bound := by
    simp only [model_adv350B3Span14_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_23.signs i (model_adv350B3Span14_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_23 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_23 valid_adv350B3Span14_23
private def model_adv350B3Span14_24 : ChartReplay 64 24 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1111394522584513693041107250050755067906582786219461587019755120701159044862169476268105089996185296955836571267803847032505708892653359691926243103504758037758529375879170532018324427190691820187484391856833653605718168640960480936119120420442440560090149033113211720223954988081478663033697282750143015091714799721173743303558073158312939057237572593921839784010708363608104071702387151319642332521186458757780683092798770501793885084196037704714345663260363135734013755411969728571162466183075551540237681354146076640712328285023546669956804369514933277619290253488780313282250271730334448695920102371035058955434417894 j.val
  caps := ![cap_adv350B3Span14_22_2,cap_adv350B3Span14_21_1,cap_adv350B3Span14_21_0,cap_adv350B3Span14_22_4,cap_adv350B3Span14_21_2,cap_adv350B3Span14_21_3]
  extra := asRow 0 0

private def leaf_adv350B3Span14_24_0 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4319969837269071203148251617797372785982366930809512467087106788431789354817663119440097006892536874530185525672361156964851625571124089404851045294878903775193339887617368471172526644866370284704146395891581545623139985069727162091521595199226112 (-2487799793618250230013/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_24_1 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4055402064879235523418314241676595533257516730874193767736659075990906891142721368304751216526536887030130549847402529420664109103468071193486055983095657858754821924793354537402678902985179995419844197319191816942974837398531927576497110824710272 (-2335439511112237011/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_24_2 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4155172777816759030199960902834700908171296079849556378972194695807197362986295516800814432537960075070114020703856667592712181370394698261000264317937526478192062196510630990269244239472738662932981937435875629266642898396539716105985307618603140 (-2392895843940306039/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_24_3 : ReplayLeaf 24 6 := (decodeReplayLeaf 16 4128335478352575332812202091552764160948735910596182809329215783090698602341500584938366579916135284962432289724396238701633139224255477439551973184572325529288724729216193053462777182011691586656909629243056133058936295309408241862809416374300806 (-1188720345371441001/250000000000000000:ℚ) true)

private def tree_adv350B3Span14_24 : ChartTree 24 6 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B3Span14_24_0)
        (.leaf leaf_adv350B3Span14_24_1))
      (.leaf leaf_adv350B3Span14_24_2))
    (.leaf leaf_adv350B3Span14_24_3)

private theorem support_adv350B3Span14_24 : ∀ j, ((model_adv350B3Span14_24.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_24_0_valid : leaf_adv350B3Span14_24_0.Valid model_adv350B3Span14_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B3Span14_24_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_24_1_valid : leaf_adv350B3Span14_24_1.Valid model_adv350B3Span14_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B3Span14_24_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_24_2_valid : leaf_adv350B3Span14_24_2.Valid model_adv350B3Span14_24 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_24) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B3Span14_24_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_24_3_valid : leaf_adv350B3Span14_24_3.Valid model_adv350B3Span14_24 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_24) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B3Span14_24_3 (by decide +kernel)

private theorem valid_adv350B3Span14_24 : tree_adv350B3Span14_24.Valid model_adv350B3Span14_24 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B3Span14_24_0_valid,leaf_adv350B3Span14_24_1_valid⟩,leaf_adv350B3Span14_24_2_valid⟩,leaf_adv350B3Span14_24_3_valid⟩

theorem middlePrimal_replay_adv350B3Span14_24 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_24.orders model_adv350B3Span14_24.signs := by
    simpa only [model_adv350B3Span14_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_24.orders model_adv350B3Span14_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_24.orders model_adv350B3Span14_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_24.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_22_2_valid
    · exact cap_adv350B3Span14_21_1_valid
    · exact cap_adv350B3Span14_21_0_valid
    · exact cap_adv350B3Span14_22_4_valid
    · exact cap_adv350B3Span14_21_2_valid
    · exact cap_adv350B3Span14_21_3_valid
  have hExtra : model_adv350B3Span14_24.extra.eval (chartPoint p X)≤model_adv350B3Span14_24.extra.bound := by
    simp only [model_adv350B3Span14_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_24.signs i (model_adv350B3Span14_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_24 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_24 valid_adv350B3Span14_24
private def cap_adv350B3Span14_25_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(27753/4000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_25_1_valid : cap_adv350B3Span14_25_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_25_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_25_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000005423/5000000000000:ℚ),(27753/4000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_25_2_valid : cap_adv350B3Span14_25_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_25_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_25_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9822481371053/10000000000000:ℚ),(7794571/100000000:ℚ),(21583/3125000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_25_3_valid : cap_adv350B3Span14_25_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_25_3) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_25_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(7794571/100000000:ℚ),(1056369/25000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_25_4_valid : cap_adv350B3Span14_25_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_25_4) (p:=(73/20:ℚ)) (caps:=![⟨(31728609233/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31728609233/5000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_25_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(27753/4000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_25_5_valid : cap_adv350B3Span14_25_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_25_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_25_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9822481385481/10000000000000:ℚ),(1056369/25000000:ℚ),(7794571/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_25_6_valid : cap_adv350B3Span14_25_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_25_6) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31728609233/5000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_25 : ChartReplay 64 101 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 10941599992730750669114081660595578694196008684545792542220651649579701826857918744566573948090266935018864341654674697035573262667922234617396952425112856020275286823470281170543904188389845457936407617540797454426182477013499959302721069240890022868104865562441263043014546421806525880445400321619335005737263540151909624101900629269080321069693747325813594479470880682122717486431512086081232275183828768629274302843192688495689557689890572739237536231417688164432173025470571736843029797143044314644198011101230758313708992285377840621155900278208119231561055651230637798786803979578131942533442561136678277692718471482374532068536796232104098406873260685350108688357386592789246512422394990834180858081479578774794211419200290766766573273899175737326836041125786412115081084653303662276594460488074925018581600072604867084483895724636411659738546735387827079878263238960879404572493071360329802866064917248604105848578893421511283086646452430033059280809848442501497724330036958035567043705384139228566965569425370116218640879854732525508197345361482979439541123538085185202318131137884437337911496805343193499788245693428120327543869065639172865831291000659760625622240447893502800859405330228164161096701897082267213182395457118916673009528722591861278850127298290928355684844519271899820889899281090207065309361359899083372509117242237592805656339264778047839512930416480225998782469324494267949364627791245092906870710637764363108201966373959219102157270888910118250234522468913491289062981994854858852736531970355759540611985805311005766423118515092004957098958022201973332614442010195659632044445462117513213791396024760892848437121548036065967787399294704696762827157486486945374127021117884391070713368395204452405710054662462629283957432896332322112239819873845223223365322518299680973678707662414151588580077286580898041635832473639170348353192119615067133866434629785341781577036421395100453447389561896105240875251167106683950769561443561808972293084118725536540183184721265166303592123349394341514750373924253771102714412176612927029523236269097354229271860787695571301001256164712202642345295837279711989900268244714290804108795106481848080294428917964193397741230757847526859880154061133770876625274680298173929315040098723173260135892693109277559365317487039395015799469639129926267592262132550418266951575871617962416641936236985165357970128330593610792460355796828827058033488526231429711110382373491838404591251539826140958271150703415649512397190355967584732848695604460234373429858583884133088266872863595534768431503980890565852879865425055415273228137667498135248930014130661627867693023 j.val
  caps := ![cap_adv350B3Span14_21_1,cap_adv350B3Span14_25_1,cap_adv350B3Span14_25_2,cap_adv350B3Span14_25_3,cap_adv350B3Span14_25_4,cap_adv350B3Span14_25_5,cap_adv350B3Span14_25_6,cap_adv350B3Span14_23_4,cap_adv350B3Span14_22_4,cap_adv350B3Span14_22_2,cap_adv350B3Span14_21_2,cap_adv350B3Span14_23_6,cap_adv350B3Span14_21_0]
  extra := asRow 0 0

private def leaf_adv350B3Span14_25_0 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4323683322228763225738239550614685055590949009522460868850482714430383194206746802412976066572974200096314494069351757295568761136053514291617740937133571387384267517439456633473825750374352678377291912691869522670900858930386597793360270303199488 (-622484576650695231/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_1 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4298587676878129313146642198559873207318292939886749465169263649684894920157273884512243484701259829002884456319813852910635830414259066096518980174049897776890955060618523351319746117665669118482369873618024412316118506814100713347626344532291714 (-49509721955069943/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_2 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4291788932896661067242208987743403231592310985256556773479634454931122442812372853595889619598502190128777621526423665724189528841807181855561513224261913889797763422788622679997038712096523239871351199122542280214473995122232327313064578161127554 (-2471570812460780811/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_3 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4293113575638842867749535311026144061890079897372435843804903783116596687127682056984901397655604069945103063872981994778901585151906893107389045081877222210618275657224089492795013646828865408398694925316657260326998168382935978331257810725667072 (-618083414126483193/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_4 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4101077156289589875520579397170182981257469816412532502686042861125111647687863668330382996858401925611796736515466037584672421622150227089702930519426898064991275964984555271102058711567981201338157189498357263890226498803921469115858564856340610 (-29521787638081443/6250000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_5 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4201376986591135013349974957189482675710607462197926812857903984437629529781289005639338892996867433110561101425930714808605474847000936519171697208143246548400009437795545519325237044990988350742556373168905935509057945902478628064580721501495424 (-1209752026665006189/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_6 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4139598510090719536262487062078998270245099809248692815577398687853667604069819260914276148083770569919231158099186934101920616393951447911303485205273602518796553672879684459775768718650184456823957438079575572002279124881851461780860979599769734 (-595981705893439641/125000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_7 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4288338990788655462147357297752491395153111044891737439727380969719571071531515892506340305576792367845174425015587567568190103185599863146622464416790257395427273028179933092289376839971739664462940735196972443034544711458693751429404081892393481 (-308698010296416729/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_8 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4276250766217511284753961774574441154532038304425675295749256739999347606794079069674119783697890525228156215883840728780929472934256629366685529117081687871142014102138368989881965258463277524192443273403711897015463755395031638831048510377259140 (-492524530792479/100000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_9 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4047393831639209744239592838096294061355658305049938210611201728128915110230170636335437707918913458220047984062835363146124070662134567410555973847297480798479813114182293582029507991478484369015179517695874116300496806149987310674868330184606219 (-299740491339885537/62500000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_10 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3639778421920440583463805131561205865040787086979724628862322537353854829698323208146855623289976659077787027793452831005608413202327984165132160393634452099225569376536529061857422410708080444365327737865976935064731706032147728819520421933646347 (-47833737116275683/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_11 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4320066393243690553010844841696986024922726412735291505559111088925610348039004909214529537042091087646289466400084917713761367935122508962622110647479963249661886519700003258158147947379198782118518900046794933002092276994510964111801208882041100 (-124392766695524986071/25000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_12 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 4036192036236736493066839876853354491322957684743109636436021624929681499495815140327930337477808692080070520750659957846164666136848333008381996993981526611279800760165805500280640760951088848744393269366306358547383927367706471121621225793159680 (-122610613569010917051/25000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_13 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3118068206103478767606167838607041609317579940347530227419014806094890250403010525628906541641078430421371828133496532135294900866234870349944416465952601226863477593811930655832017363729279221122598144389602700062142294127845994878557544680272006 (-48430647093596583/10000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_14 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3735798585114921035524661966713573094610315432867574575753413650273093721594899719575388135329679960918097603872788249495538496004338448685316534854378296730557522927294916251399758540026556033358192587933109550958151270395095590922276579419128328 (-1244551965531127863/250000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_15 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 3240383710260951385414515647870335374555584471190593364210561716372624294344732115271629264372505428007103499344950300991436725320791561498172823373393121461457117478455510564595221448683420393145684863761056227185747073450933748009268791655006340 (-2425933022663423907/500000000000000000:ℚ) true)
private def leaf_adv350B3Span14_25_16 : ReplayLeaf 101 13 := (decodeReplayLeaf 16 2632085680462651403450783547665544668037557480224047361011203976533813110549989464137554598197344211199618484258646806215222538689212849086296875280190657778585494335981145354177099805733984521067711698838549602120679108660530659755941643237753355 (-608714841667709146977/125000000000000000000:ℚ) true)

private def tree_adv350B3Span14_25 : ChartTree 101 13 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_adv350B3Span14_25_0)
                    (.leaf leaf_adv350B3Span14_25_1))
                  (.leaf leaf_adv350B3Span14_25_2))
                (.leaf leaf_adv350B3Span14_25_3))
              (.leaf leaf_adv350B3Span14_25_4))
            (.leaf leaf_adv350B3Span14_25_5))
          (.leaf leaf_adv350B3Span14_25_6))
        (.leaf leaf_adv350B3Span14_25_7))
      (.split 1 true
        (.leaf leaf_adv350B3Span14_25_8)
        (.split 2 true
          (.leaf leaf_adv350B3Span14_25_9)
          (.leaf leaf_adv350B3Span14_25_10))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B3Span14_25_11)
        (.split 1 true
          (.leaf leaf_adv350B3Span14_25_12)
          (.leaf leaf_adv350B3Span14_25_13)))
      (.split 2 true
        (.leaf leaf_adv350B3Span14_25_14)
        (.split 1 true
          (.leaf leaf_adv350B3Span14_25_15)
          (.leaf leaf_adv350B3Span14_25_16))))

private theorem support_adv350B3Span14_25 : ∀ j, ((model_adv350B3Span14_25.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_25_0_valid : leaf_adv350B3Span14_25_0.Valid model_adv350B3Span14_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B3Span14_25_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_1_valid : leaf_adv350B3Span14_25_1.Valid model_adv350B3Span14_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B3Span14_25_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_2_valid : leaf_adv350B3Span14_25_2.Valid model_adv350B3Span14_25 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B3Span14_25_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_3_valid : leaf_adv350B3Span14_25_3.Valid model_adv350B3Span14_25 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B3Span14_25_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_4_valid : leaf_adv350B3Span14_25_4.Valid model_adv350B3Span14_25 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B3Span14_25_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_5_valid : leaf_adv350B3Span14_25_5.Valid model_adv350B3Span14_25 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B3Span14_25_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_6_valid : leaf_adv350B3Span14_25_6.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B3Span14_25_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_7_valid : leaf_adv350B3Span14_25_7.Valid model_adv350B3Span14_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B3Span14_25_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_8_valid : leaf_adv350B3Span14_25_8.Valid model_adv350B3Span14_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B3Span14_25_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_9_valid : leaf_adv350B3Span14_25_9.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B3Span14_25_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_10_valid : leaf_adv350B3Span14_25_10.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B3Span14_25_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_11_valid : leaf_adv350B3Span14_25_11.Valid model_adv350B3Span14_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B3Span14_25_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_12_valid : leaf_adv350B3Span14_25_12.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_25_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_13_valid : leaf_adv350B3Span14_25_13.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_25_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_14_valid : leaf_adv350B3Span14_25_14.Valid model_adv350B3Span14_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv350B3Span14_25_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_15_valid : leaf_adv350B3Span14_25_15.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B3Span14_25_15 (by decide +kernel)
private theorem leaf_adv350B3Span14_25_16_valid : leaf_adv350B3Span14_25_16.Valid model_adv350B3Span14_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B3Span14_25_16 (by decide +kernel)

private theorem valid_adv350B3Span14_25 : tree_adv350B3Span14_25.Valid model_adv350B3Span14_25 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B3Span14_25_0_valid,leaf_adv350B3Span14_25_1_valid⟩,leaf_adv350B3Span14_25_2_valid⟩,leaf_adv350B3Span14_25_3_valid⟩,leaf_adv350B3Span14_25_4_valid⟩,leaf_adv350B3Span14_25_5_valid⟩,leaf_adv350B3Span14_25_6_valid⟩,leaf_adv350B3Span14_25_7_valid⟩,⟨leaf_adv350B3Span14_25_8_valid,⟨leaf_adv350B3Span14_25_9_valid,leaf_adv350B3Span14_25_10_valid⟩⟩⟩,⟨⟨leaf_adv350B3Span14_25_11_valid,⟨leaf_adv350B3Span14_25_12_valid,leaf_adv350B3Span14_25_13_valid⟩⟩,⟨leaf_adv350B3Span14_25_14_valid,⟨leaf_adv350B3Span14_25_15_valid,leaf_adv350B3Span14_25_16_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_25 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_25.orders model_adv350B3Span14_25.signs := by
    simpa only [model_adv350B3Span14_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_25.orders model_adv350B3Span14_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_25.orders model_adv350B3Span14_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_25.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_21_1_valid
    · exact cap_adv350B3Span14_25_1_valid
    · exact cap_adv350B3Span14_25_2_valid
    · exact cap_adv350B3Span14_25_3_valid
    · exact cap_adv350B3Span14_25_4_valid
    · exact cap_adv350B3Span14_25_5_valid
    · exact cap_adv350B3Span14_25_6_valid
    · exact cap_adv350B3Span14_23_4_valid
    · exact cap_adv350B3Span14_22_4_valid
    · exact cap_adv350B3Span14_22_2_valid
    · exact cap_adv350B3Span14_21_2_valid
    · exact cap_adv350B3Span14_23_6_valid
    · exact cap_adv350B3Span14_21_0_valid
  have hExtra : model_adv350B3Span14_25.extra.eval (chartPoint p X)≤model_adv350B3Span14_25.extra.bound := by
    simp only [model_adv350B3Span14_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_25.signs i (model_adv350B3Span14_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_25 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_25 valid_adv350B3Span14_25
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![true,false,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_21 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_22 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_23 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_24 p ha hb X h
  · exact middlePrimal_replay_adv350B3Span14_25 p ha hb X h

#print axioms solution
