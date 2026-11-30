-- Prove2me | solution 1 for Hlawka350.advB1Span8p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:09:49.510007+00:00
-- url     : https://prove2.me/submissions/335ef2a2-0bfb-480a-b3c9-00afe7b63a2b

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
private def cap_adv350B1Span8_21_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_21_0_valid : cap_adv350B1Span8_21_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_21_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_21_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_21_1_valid : cap_adv350B1Span8_21_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_21_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_21_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_21_2_valid : cap_adv350B1Span8_21_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_21_2) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_21_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_21_3_valid : cap_adv350B1Span8_21_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_21_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_21 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 436287207882285221146391510034324043344327737491902192253588920548262195246172486600405375798061000429572927519770255166478464504511608336416520191569478293888505668292652996193522737018471729366310362658560773077445317776434064059130805445243187521337334549018343729158332445636248495053388440874483121684218911802710976795132009442412992702852462453341690613462947610478490231983631363270103309295280256880028726585884943772501145814345248124602621992146982288995179346216369603980663196579 j.val
  caps := ![cap_adv350B1Span8_21_0,cap_adv350B1Span8_21_1,cap_adv350B1Span8_21_2,cap_adv350B1Span8_21_3]
  extra := asRow 0 0

private def leaf_adv350B1Span8_21_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 4193995859270977118707427125534080356107743934844103078414248598285877877707932444382739852108924397807580991714300392566509359672223993826044038608268026864038049981277524290145763858079912895312889602555951310547318346179362338695211069464477952 (-473836919422416249/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_21_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3956501267355888991108457371052968288133734168640349598312341158383533176046092653541085087366841402455830341691778659355513773275948050406011440735446023751698665665490432304460318987742117191481254498397726754641496770858965815137986003077296258 (-113924207183493471/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_21_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 3769888157729734604094904904213012475279207544500215600320725885004220593917940051089813061622796606047116556789124783040948628668648269973960991128057108557663541521050139407413617010322583268904510062879101638349144681244673951761084328659267840 (-434203350936960154461/100000000000000000000:ℚ) true)

private def tree_adv350B1Span8_21 : ChartTree 19 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B1Span8_21_0)
      (.leaf leaf_adv350B1Span8_21_1))
    (.leaf leaf_adv350B1Span8_21_2)

private theorem support_adv350B1Span8_21 : ∀ j, ((model_adv350B1Span8_21.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_21_0_valid : leaf_adv350B1Span8_21_0.Valid model_adv350B1Span8_21 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_21) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_21_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_21_1_valid : leaf_adv350B1Span8_21_1.Valid model_adv350B1Span8_21 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_21) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_21_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_21_2_valid : leaf_adv350B1Span8_21_2.Valid model_adv350B1Span8_21 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_21) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_21_2 (by decide +kernel)

private theorem valid_adv350B1Span8_21 : tree_adv350B1Span8_21.Valid model_adv350B1Span8_21 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_21_0_valid,leaf_adv350B1Span8_21_1_valid⟩,leaf_adv350B1Span8_21_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_21 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_21.orders model_adv350B1Span8_21.signs := by
    simpa only [model_adv350B1Span8_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_21.orders model_adv350B1Span8_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_21.orders model_adv350B1Span8_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_21.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_21_0_valid
    · exact cap_adv350B1Span8_21_1_valid
    · exact cap_adv350B1Span8_21_2_valid
    · exact cap_adv350B1Span8_21_3_valid
  have hExtra : model_adv350B1Span8_21.extra.eval (chartPoint p X)≤model_adv350B1Span8_21.extra.bound := by
    simp only [model_adv350B1Span8_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_21.signs i (model_adv350B1Span8_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_21 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_21 valid_adv350B1Span8_21
private def cap_adv350B1Span8_22_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_22_2_valid : cap_adv350B1Span8_22_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_22_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_22_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_22_5_valid : cap_adv350B1Span8_22_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_22_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_22 : ChartReplay 64 17 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 26035640294950314584046920955269979537952531951519904514411058728195079698018582879176846677164325251941439577845485181426784605274242536750658753621474127577610707028353948891468169852280718490272086232499727644136471082131370708439148554440782773276845328470384289122265188434047036398313238983228578159939026759237002498923388057611708442302753024027309593218110838721416232706625977782329621411767071925740404564413837257623631151762339 j.val
  caps := ![cap_adv350B1Span8_21_0,cap_adv350B1Span8_21_1,cap_adv350B1Span8_22_2,cap_adv350B1Span8_21_2,cap_adv350B1Span8_21_3,cap_adv350B1Span8_22_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_22_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 4119881503975870086445188300347710280866708914795989483153237251631258029371467297999711734934707857356841506046799433404531886526818728185833029993268400761084606312921844958948246260773357337568390915901238384546480012048294789320967386894409856 (-118628606215775649/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_22_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3960033465673187866044940647755620093113890323085441898900883857858309327254857784090264304230505456787360114504870262734654735905511967916910384929997392500987900077621088224590812427903854360790115806851524386982939382398394606181737386470027394 (-456103655942069757/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_22_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3752217867388740432408144640742526178007361385434000597641429818573109026395273655692937972833049342052029687695590539328479878429327891823079609152407205603588659177716324205736647140654961551744317870522788749148301292290505823369229769877270784 (-54021017929205940531/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_22_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3838990979239903972779350855545568949023873890840347428301205136592514658331863298039145487406333427193285395854110071315743898495987368940960514951274029278449031068576444653520504709240301102454669728183575450217574565591623899420494309293846656 (-442162381053664881/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_22 : ChartTree 17 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350B1Span8_22_0)
        (.leaf leaf_adv350B1Span8_22_1))
      (.leaf leaf_adv350B1Span8_22_2))
    (.leaf leaf_adv350B1Span8_22_3)

private theorem support_adv350B1Span8_22 : ∀ j, ((model_adv350B1Span8_22.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_22_0_valid : leaf_adv350B1Span8_22_0.Valid model_adv350B1Span8_22 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_22_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_22_1_valid : leaf_adv350B1Span8_22_1.Valid model_adv350B1Span8_22 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_22) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_22_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_22_2_valid : leaf_adv350B1Span8_22_2.Valid model_adv350B1Span8_22 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_22) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_22_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_22_3_valid : leaf_adv350B1Span8_22_3.Valid model_adv350B1Span8_22 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_22) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B1Span8_22_3 (by decide +kernel)

private theorem valid_adv350B1Span8_22 : tree_adv350B1Span8_22.Valid model_adv350B1Span8_22 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B1Span8_22_0_valid,leaf_adv350B1Span8_22_1_valid⟩,leaf_adv350B1Span8_22_2_valid⟩,leaf_adv350B1Span8_22_3_valid⟩

theorem middlePrimal_replay_adv350B1Span8_22 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_22.orders model_adv350B1Span8_22.signs := by
    simpa only [model_adv350B1Span8_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_22.orders model_adv350B1Span8_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_22.orders model_adv350B1Span8_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_22.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_21_0_valid
    · exact cap_adv350B1Span8_21_1_valid
    · exact cap_adv350B1Span8_22_2_valid
    · exact cap_adv350B1Span8_21_2_valid
    · exact cap_adv350B1Span8_21_3_valid
    · exact cap_adv350B1Span8_22_5_valid
  have hExtra : model_adv350B1Span8_22.extra.eval (chartPoint p X)≤model_adv350B1Span8_22.extra.bound := by
    simp only [model_adv350B1Span8_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_22.signs i (model_adv350B1Span8_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_22 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_22 valid_adv350B1Span8_22
private def cap_adv350B1Span8_23_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_23_1_valid : cap_adv350B1Span8_23_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_23_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_23_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_23_4_valid : cap_adv350B1Span8_23_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_23_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_23_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_23_6_valid : cap_adv350B1Span8_23_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_23_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_23 : ChartReplay 64 72 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 5475412699083586573417190263764950085969071337663854504350756216157331866135104585685255127030818150068239089390567285298131743448648587580345583439789371193952354085782772217864521739904388517113740764904024775383173896835615802704099371286230495807885916393771261351484684128749225522849764552319890308888950603560303755001279637084554431561653993313929875048579789301287679178784070944953935363958862800637392842037064085086700801290282045762912868253649707313230895108784912325339289873251929954314598146063338896165966452409110236085315194847612306156299822902783279017505158731620882609010112488090030994200914657094267311581358042639956532524174056334957812930460412573139261498930422464887131033476884624470215938857526476516685017273646807336777857866226721258835978205117590672890579740613968465088497034087556845182107384015747158959441341582349520172011308643661102037102972729854905383272838244191689451089250509176356006440007034223342995141631145414794740898851263815365296233100939439209977869800563488466070188638927195833355472783462978143402536126711181960236132287304840569447629151312446837062519301566701243222059340803725057378841460194141215459677313427273959173414527089558715252852897365700417794573437919294986282780755264911559308811516821706978034162305085633834563917349687058878368981418817546569351431639469186294822943874854998896332628892898236127932647571627150720214872101941559224272078486327106492425893758499061339147787350204917303288375034496338558217186357678088817324650747060168583093898875857169938796378085027040911053195582247132771235845643467984078238238618053171076044782406354349393505185173420580976533930535545832250547857221718839160759590650335931042338917165604514154965540738208180969868003011386383937821226536464398263526116803268159058303153680041618588685434310446895903010902543359445076464395981163425 j.val
  caps := ![cap_adv350B1Span8_21_1,cap_adv350B1Span8_23_1,cap_adv350B1Span8_22_2,cap_adv350B1Span8_21_2,cap_adv350B1Span8_23_4,cap_adv350B1Span8_21_3,cap_adv350B1Span8_23_6,cap_adv350B1Span8_21_0,cap_adv350B1Span8_22_5]
  extra := asRow 0 0

private def leaf_adv350B1Span8_23_0 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 4121360110129430168403322998172045623443173526221783511845025509553715390318513484019854930830843329920459763220090786368498781946093619115932449442757341376011742742761413445443179221720121461928357383816441985890290135430827671558093229909225728 (-18987389041809958893/4000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_1 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3834388356230677302906928465775210860281867727093555058255350462875916875955669767361885914171266509729689670816313153449161250961704031883503661373570705355530770286943297075303133274860776317518693899504137470744667432555442882186419243992952962 (-11040806976797019/2500000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_2 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3950466584059475436110364766583589827465910608373589487770031953738432729325084870850597095168009102729952334657664271298777411537587101068760066461222005844108231590312008228131384925622742669585367949795284010941455961955298229128513792738689282 (-91000355690855673/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_3 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3989020444430965173850512951155300566082253641639802270249329785332540180061448474079119832373025582981268189174049955807784086557579806763092806769357821405243094256489221032787681386535318269607686709909783829815130106378345236926528768805273858 (-459442275189503163/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_4 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3968285836801023145073674749042869012526608213460087914563511618812520755628909742275499010074127904976686595752273452559688370534228616392387400786290082973757042609183176448827893718601952062706803565169473283270498654453907481672634342389678338 (-18282165698777517/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_5 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3980820219259749335528825386428091096918541681473355135159019234186719488238827187473017543056345329840929452919154908268506919386135563609953526939616724021197965153539790146746122721633031340699235280895446444654916038191907292523108342498660480 (-458497807777084377/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_6 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 4089435271934546687970645792422145106503604069840856072235724909534987233153552469034103184756587407460924051173065674955897985557067565611548757246814152394643578946804936135451998987648618754369258470877739846927282508318209967414627549804601606 (-294379830782742673119/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_7 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3991391131937305621158319003790479633785156973267462630350457008107890701818879801642977861307206122538648485478724822899626519397256630806928708317262434129925707323993811334983464049831565931959604325484148385135310434833158766028804263763869954 (-91943066814906033/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_8 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3954349087556883302761825174238641893265037868859236892851017202157776712261135837911137294342301875412478897317099056869275029675533368490777596697716196239941323407596515686667727281518629180211713166678968073686222436812012754862165672562098432 (-284655591025359869049/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_9 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3942484762407868035040951631928697511646075384804471064409873156121337776158573509373609893333191182047538614391601400058959831005554881496184030969505876426737407406787409003935187424896781723972405591578107283514763596541181151753145503915720833 (-70950384004127294943/15625000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_10 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3995065181842891110098960705531066193348184236371789621674776835584062527527036502687397129436374429326204864313162194519012945309740119659765562979858692387890983124716446449258630414270112015079304863955763638742892139237717797504726696276402440 (-575173132451473595679/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_11 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 3956506919539997694189235203709962973019938115120145843323558222036067997896062511649452790780435614320398008627285668188041485931323356086988395319209106151061133527613801373561227589242164148172316078409180113723396811719140225337879881877098627 (-284810920753544783199/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_23_12 : ReplayLeaf 72 9 := (decodeReplayLeaf 16 2538874366254159823840124018001892969001499690029113581391358163181479302173891962877795502122876911484019282037388354644229732002171881001743245171400736364752163267430456853868383916297032851723242759806167519860933396960860660452699731723911430 (-375511936885653/80000000000000:ℚ) true)

private def tree_adv350B1Span8_23 : ChartTree 72 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B1Span8_23_0)
              (.leaf leaf_adv350B1Span8_23_1))
            (.leaf leaf_adv350B1Span8_23_2))
          (.leaf leaf_adv350B1Span8_23_3))
        (.leaf leaf_adv350B1Span8_23_4))
      (.split 0 true
        (.leaf leaf_adv350B1Span8_23_5)
        (.leaf leaf_adv350B1Span8_23_6)))
    (.split 0 false
      (.split 2 false
        (.leaf leaf_adv350B1Span8_23_7)
        (.split 0 true
          (.leaf leaf_adv350B1Span8_23_8)
          (.leaf leaf_adv350B1Span8_23_9)))
      (.split 2 false
        (.leaf leaf_adv350B1Span8_23_10)
        (.split 0 true
          (.leaf leaf_adv350B1Span8_23_11)
          (.leaf leaf_adv350B1Span8_23_12))))

private theorem support_adv350B1Span8_23 : ∀ j, ((model_adv350B1Span8_23.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_23_0_valid : leaf_adv350B1Span8_23_0.Valid model_adv350B1Span8_23 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B1Span8_23_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_1_valid : leaf_adv350B1Span8_23_1.Valid model_adv350B1Span8_23 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_23_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_2_valid : leaf_adv350B1Span8_23_2.Valid model_adv350B1Span8_23 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_23_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_3_valid : leaf_adv350B1Span8_23_3.Valid model_adv350B1Span8_23 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_23_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_4_valid : leaf_adv350B1Span8_23_4.Valid model_adv350B1Span8_23 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B1Span8_23_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_5_valid : leaf_adv350B1Span8_23_5.Valid model_adv350B1Span8_23 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_23_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_6_valid : leaf_adv350B1Span8_23_6.Valid model_adv350B1Span8_23 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350B1Span8_23_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_7_valid : leaf_adv350B1Span8_23_7.Valid model_adv350B1Span8_23 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B1Span8_23_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_8_valid : leaf_adv350B1Span8_23_8.Valid model_adv350B1Span8_23 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_adv350B1Span8_23_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_9_valid : leaf_adv350B1Span8_23_9.Valid model_adv350B1Span8_23 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_adv350B1Span8_23_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_10_valid : leaf_adv350B1Span8_23_10.Valid model_adv350B1Span8_23 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false false) leaf_adv350B1Span8_23_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_11_valid : leaf_adv350B1Span8_23_11.Valid model_adv350B1Span8_23 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv350B1Span8_23_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_23_12_valid : leaf_adv350B1Span8_23_12.Valid model_adv350B1Span8_23 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_23) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv350B1Span8_23_12 (by decide +kernel)

private theorem valid_adv350B1Span8_23 : tree_adv350B1Span8_23.Valid model_adv350B1Span8_23 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_23_0_valid,leaf_adv350B1Span8_23_1_valid⟩,leaf_adv350B1Span8_23_2_valid⟩,leaf_adv350B1Span8_23_3_valid⟩,leaf_adv350B1Span8_23_4_valid⟩,⟨leaf_adv350B1Span8_23_5_valid,leaf_adv350B1Span8_23_6_valid⟩⟩,⟨⟨leaf_adv350B1Span8_23_7_valid,⟨leaf_adv350B1Span8_23_8_valid,leaf_adv350B1Span8_23_9_valid⟩⟩,⟨leaf_adv350B1Span8_23_10_valid,⟨leaf_adv350B1Span8_23_11_valid,leaf_adv350B1Span8_23_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_23 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_23.orders model_adv350B1Span8_23.signs := by
    simpa only [model_adv350B1Span8_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_23.orders model_adv350B1Span8_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_23.orders model_adv350B1Span8_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_23.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_21_1_valid
    · exact cap_adv350B1Span8_23_1_valid
    · exact cap_adv350B1Span8_22_2_valid
    · exact cap_adv350B1Span8_21_2_valid
    · exact cap_adv350B1Span8_23_4_valid
    · exact cap_adv350B1Span8_21_3_valid
    · exact cap_adv350B1Span8_23_6_valid
    · exact cap_adv350B1Span8_21_0_valid
    · exact cap_adv350B1Span8_22_5_valid
  have hExtra : model_adv350B1Span8_23.extra.eval (chartPoint p X)≤model_adv350B1Span8_23.extra.bound := by
    simp only [model_adv350B1Span8_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_23.signs i (model_adv350B1Span8_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_23 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_23 valid_adv350B1Span8_23
private def model_adv350B1Span8_24 : ChartReplay 64 25 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 85606881806779669454771421995586202611863690970035670289286802592011155085645920013502042132032307035941030531539922765669745862478616592693859775279061878444846728171074821854324710315850055585375333602423780823707599819120388552199949802388434934279472171351816813746142449015886300570516829389836206728978483435524196270609018825766827767017715837266221819358833530327860973772105106955041218599103208150390700462116815954910521741760318642466766130539245862751348948675301770193974844702810082717782139891851247489576509791849897353269131371869175692843874093390414566359352802995375173319201206770742022190144849321167778065533710031053659096 j.val
  caps := ![cap_adv350B1Span8_21_1,cap_adv350B1Span8_23_1,cap_adv350B1Span8_22_2,cap_adv350B1Span8_21_2,cap_adv350B1Span8_22_5,cap_adv350B1Span8_23_4,cap_adv350B1Span8_21_3]
  extra := asRow 0 0

private def leaf_adv350B1Span8_24_0 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 4118828817244210736524438691209856232552683117191370927339409579354929309665795203010655946361545481131966953041846426312053685576770138334910809161905696289202378181166802496373210650251048128962736467784800876665363604297309016072605885017690240 (-4743931867975713/1000000000000000:ℚ) true)
private def leaf_adv350B1Span8_24_1 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3768441276738593286065653896489065253539630036454658833389413270210562125549609785249351249621911989996205823591673238526549010092605536781771972227009162156678144938047202520396136718931438883307106906196089722797441652063407695669605949594534018 (-54254587461329667/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_24_2 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3969785619109793940399827666440375862756918330509549731959500909376087017075925792000093262324671839926434753223227790243976297322613642847659626963694790893973114568704130802958968385609608303840816646314770704264374721129825500517140024722030850 (-457226877706966347/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_24_3 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3929529461538066427184659422793498235808211008259428186369234607929221339306531465971440212094531643120827449895624069225680011877203291793268768762399426876211412889808203915185762057893295446708253751325904777966271572594362538344198904136556672 (-452590302903375657/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_24_4 : ReplayLeaf 25 7 := (decodeReplayLeaf 16 3950599840160408333242139029545984843936862292417923668720816947336404129355877581868511316947086011081645620643916379573735070286731309083786185003906117596420632967158175383936519344615800485193152734442747027695493833450304030473671570919370886 (-45501712940346003/10000000000000000:ℚ) true)

private def tree_adv350B1Span8_24 : ChartTree 25 7 :=
  .split 1 true
    (.split 0 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_24_0)
          (.leaf leaf_adv350B1Span8_24_1))
        (.leaf leaf_adv350B1Span8_24_2))
      (.leaf leaf_adv350B1Span8_24_3))
    (.leaf leaf_adv350B1Span8_24_4)

private theorem support_adv350B1Span8_24 : ∀ j, ((model_adv350B1Span8_24.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_24_0_valid : leaf_adv350B1Span8_24_0.Valid model_adv350B1Span8_24 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B1Span8_24_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_24_1_valid : leaf_adv350B1Span8_24_1.Valid model_adv350B1Span8_24 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_24) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_24_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_24_2_valid : leaf_adv350B1Span8_24_2.Valid model_adv350B1Span8_24 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_24) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_24_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_24_3_valid : leaf_adv350B1Span8_24_3.Valid model_adv350B1Span8_24 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_24) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_24_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_24_4_valid : leaf_adv350B1Span8_24_4.Valid model_adv350B1Span8_24 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_24) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_24_4 (by decide +kernel)

private theorem valid_adv350B1Span8_24 : tree_adv350B1Span8_24.Valid model_adv350B1Span8_24 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_24_0_valid,leaf_adv350B1Span8_24_1_valid⟩,leaf_adv350B1Span8_24_2_valid⟩,leaf_adv350B1Span8_24_3_valid⟩,leaf_adv350B1Span8_24_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_24 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_24.orders model_adv350B1Span8_24.signs := by
    simpa only [model_adv350B1Span8_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_24.orders model_adv350B1Span8_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_24.orders model_adv350B1Span8_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_24.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_21_1_valid
    · exact cap_adv350B1Span8_23_1_valid
    · exact cap_adv350B1Span8_22_2_valid
    · exact cap_adv350B1Span8_21_2_valid
    · exact cap_adv350B1Span8_22_5_valid
    · exact cap_adv350B1Span8_23_4_valid
    · exact cap_adv350B1Span8_21_3_valid
  have hExtra : model_adv350B1Span8_24.extra.eval (chartPoint p X)≤model_adv350B1Span8_24.extra.bound := by
    simp only [model_adv350B1Span8_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_24.signs i (model_adv350B1Span8_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_24 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_24 valid_adv350B1Span8_24
private def cap_adv350B1Span8_25_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_1_valid : cap_adv350B1Span8_25_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_25_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(814943/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_2_valid : cap_adv350B1Span8_25_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_25_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_3_valid : cap_adv350B1Span8_25_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_25_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_4_valid : cap_adv350B1Span8_25_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_4) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_25_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_5_valid : cap_adv350B1Span8_25_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_5) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_25_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_6_valid : cap_adv350B1Span8_25_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_25_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_25_7_valid : cap_adv350B1Span8_25_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_25_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_25 : ChartReplay 64 112 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 15401325408166087933971078629943102376356071531186860990991344113391406414414987410053309875971619541661041218361592030191779868454925595749110312236667556997702869056256059294790226630207855895073600787502943769098818819925671903905402897293469806091721485228353083275689824656739247370183362838679940964019350691313880418283237071550979288916354262672552896214868422235142828862064975024519596272857710656779758702915429113382470318847343211533185511861438037291775629963855085926454599371173409060888968316418583420603566764947681106653954680378759901145889788575536173044007883186084442576159512954843406473277823552226543901244160263065552389661484919027530690507706148154572169761833496746982527693767594317967722841607912076403987012188387179191369123732408094064904474014955073929956539255042570814903158969497762875533581308331562361438841477315711475346417407397855364842546902307144808893517305055127379613098230730765934553595277488317171940520073533069480628776164504379406874998176754135044373198989496698158411116960645873969458260977579571937080267373875445723124189831089863176002339997779618912837972081967931318279856501975423830287602542771735517403583510008367693970210131275508431770231955612439132365020880508254299637295032299642536500130072158814189754535078596715129064818739408639212880506334350182820871306842357050388971187503833348868480573775735478991277866239874936892965386894502087889205383825233619409106648892582165057534607050196369782038253137778824426171370811732199549234026084592668323879447346381884075461723973198045058252587965460932847297679692142070033460445486221718529687773231363723294250632896971268467633735054346408475284367370043111269231975761301613743613648326924819307688959927272906728093673918907745182097611985798417553429924264554358140024246002507447412081231100526925629276725543415000104300753902842753954179381483826780339345057090523140975240520406502095002933114186586147792970967744656835863285344617002830551476247153070477946845560027810094608157294151344129084746077014789294047363133852120452277079815491674919775948008238479902810440650808988429548558726015169663084035761174516333904554381007177826908158250095615907080302591903962925488109022447719733086568148143539095400362012207179502712343890746278444247450196360199402500762106540415476114887743035021450589529328571373793530371680000063137759985466926916745180143921016687500315117610997944291479279834260360605583192017933965125868818159867856030188105835238953103116820015103589253715021736063278361611240535318648831019032929002305057739423011898485047454803568331107204948628887572666407676886570364631880740035631644926744200325483501249601772713310852001523965954601362559701368397181829863264324621788555714708035143998867369244664801053047594762097642968835277258521095573919524956116654805662794837162523121275501384032843938088677293847105140872634437778562931 j.val
  caps := ![cap_adv350B1Span8_21_1,cap_adv350B1Span8_25_1,cap_adv350B1Span8_25_2,cap_adv350B1Span8_25_3,cap_adv350B1Span8_25_4,cap_adv350B1Span8_25_5,cap_adv350B1Span8_25_6,cap_adv350B1Span8_25_7,cap_adv350B1Span8_23_1,cap_adv350B1Span8_22_5,cap_adv350B1Span8_22_2,cap_adv350B1Span8_21_2,cap_adv350B1Span8_21_0,cap_adv350B1Span8_23_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_25_0 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4125965468066451353248584976603881442227045820877588629880370002570838485230151858825227102018047714592552822892120546388312572937630897387272317970967720877131664869084521018683799318675955278593595252501771685640240019047479005924552577151762688 (-237607575549108333/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_1 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4079033169419254122797913417441729283425983149627618592233521350534821098912076133042938603095653540544010061942048514421347811502731059193357805639581322056522413100078943621439493765528862788598341158161464828261924977645007077199743866820882560 (-234904827765889047/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_2 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4106777709550280483634774370579457989374662507060343637088046947417703592213626687058831039318856885114736494528579923861020380719417144957958110910378623278832221940022357455269842358815329395359345799888183378874949978162595258225088030205157506 (-9460103621811201/2000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_3 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4106556909712985394169113449206883581476188877252088796427352259666227380889715581505224150436857531082120399621427026506471294926005641524544313835596345236767726616684327450481048170478884688386728241517534298785130694708523069378779372987224194 (-29561234412446121/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_4 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4103510747135208465885102834786635821420315134770189895532250431280556026307412354291501922817461244424756116060640877044168553150657126478876134678496327391856667066092905377466017722781585524886227931982434289696788502236816044283667508046692608 (-94525780736137149/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_5 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3911495868598205823151915613577520498312737433567266809763567718852601307897607816967949938652414512206099129581897212847203225845823137540028430744759801081207306526361141869065834989504045000667342224419323400935102651508769000436595051806969986 (-18020530285251357/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_6 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4012187444747682490055408135018688803292721644157070695120354566028473210678119787191805385695007458876452823718767460995351787414691892264107313583047915719002086186596367293353494994858855877716341059350867700490615103977829574314871952848814345 (-23105529359467107/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_7 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3978813146915451838713396687535847122089154191750040289618433323786403106306758414538496606742387574618479573543260862694944791430114600457136904630913852605452233279660877936925611205118437857629234269535007856871812757204817054742855576824049798 (-91653328705880169/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_8 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4099666793096242078347628804410970854621084854248675590032450067360495182926929618512005709922124652716863516434489623271884399251283104581831581451325138315860654766108338553555603969810641659021222786191253492639959642512203793857307180364038666 (-47218616153694873/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_9 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4091092898647470211483145367432111931867349291668965170237241975180111609785304216106101228640268324112254212239201661894951789901773503166251430964592928820416697973874498549970479604482078229853400164986665587273351927054237742185385224529084939 (-471198657766332057/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_10 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3990441851523217674353291721803874878762823366479270556162495007261884999907688876928890749333612831178845378219855541825530141006330128446437796364094927167967078967443225397699688372958535699197051317152753957470513051995547828231167532022026508 (-2298029979715515416883/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_11 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3743293172868164067412495489882317117350526619135488839447684037030037284126511110727475082636904227130773018265554874549401131842072440131339671859665878528067336940526422305890742974410695980454560161659076981679548538980881064156725123355869709 (-45834276971105493/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_12 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4126425769437771192858854919091325460068930119756407798803709142315022500069363335893003006109275617118159626355920126086502250967710843284997272333553890549095716234500228078951153163133071507655644246089659832232945016882314122671697567355601418 (-95053636576123473/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_13 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 4015425521115856026199352885393038753931061751170658515761131590120220021066613601820625589206752563229752009159721632810783837749645657766378039079766768936097888955696117120994203492375745656979258314691455678939361905164858547744073615719629312 (-588427537141486152861/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_14 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3064494773456584179445466472525736852085168161211406361550667145869639095793569230594482472708489257734705639454124350322072213494330742196350658086974911980406235383100115938052378053151080374972268656015785548381298305472049924050987352570531974 (-233233203765920931/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_15 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3946726453088983343463473562192612885414356533877875476391754411803123808744534488080690443539700409319401674703640205173338275200021748390528044949709796964739618985712742263048394957196349886251807663983207674766513694734895654521507039651954823 (-227285502171554613/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_16 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3366238966345822913999129690821604519243754745190054513860739062885560732966524835934339655795358546674451765110288688622878269827400435882557450687670102877085032673075918491533196277289934257705127539176502230817335718744265110781189844114764044 (-465978740409774923091/100000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_17 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 3182873388123931508459995916936749062314237449530478915166515586498419216560748374608518671495710547096481862221124333532592062307779777977929019678428917325369509738859068922127526390862597395252530054403585743965837324034936856384826513650536580 (-233387783597236509/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_25_18 : ReplayLeaf 112 14 := (decodeReplayLeaf 16 2274340533015910938579688936613608814123849076666871722751983020453869063351410295725070169459594359648929748935465531609289585439455697784633709103100726059298786494654055119672975370290187642148520296772187220841050296132341836706774240291029517 (-117711540646651767/25000000000000000:ℚ) true)

private def tree_adv350B1Span8_25 : ChartTree 112 14 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.split 1 true
                      (.leaf leaf_adv350B1Span8_25_0)
                      (.leaf leaf_adv350B1Span8_25_1))
                    (.leaf leaf_adv350B1Span8_25_2))
                  (.leaf leaf_adv350B1Span8_25_3))
                (.leaf leaf_adv350B1Span8_25_4))
              (.leaf leaf_adv350B1Span8_25_5))
            (.leaf leaf_adv350B1Span8_25_6))
          (.leaf leaf_adv350B1Span8_25_7))
        (.leaf leaf_adv350B1Span8_25_8))
      (.split 1 true
        (.leaf leaf_adv350B1Span8_25_9)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_25_10)
          (.leaf leaf_adv350B1Span8_25_11))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B1Span8_25_12)
        (.split 1 true
          (.leaf leaf_adv350B1Span8_25_13)
          (.leaf leaf_adv350B1Span8_25_14)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B1Span8_25_15)
          (.leaf leaf_adv350B1Span8_25_16))
        (.split 1 true
          (.leaf leaf_adv350B1Span8_25_17)
          (.leaf leaf_adv350B1Span8_25_18))))

private theorem support_adv350B1Span8_25 : ∀ j, ((model_adv350B1Span8_25.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_25_0_valid : leaf_adv350B1Span8_25_0.Valid model_adv350B1Span8_25 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv350B1Span8_25_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_1_valid : leaf_adv350B1Span8_25_1.Valid model_adv350B1Span8_25 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_25_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_2_valid : leaf_adv350B1Span8_25_2.Valid model_adv350B1Span8_25 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_25_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_3_valid : leaf_adv350B1Span8_25_3.Valid model_adv350B1Span8_25 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_25_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_4_valid : leaf_adv350B1Span8_25_4.Valid model_adv350B1Span8_25 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 true true) leaf_adv350B1Span8_25_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_5_valid : leaf_adv350B1Span8_25_5.Valid model_adv350B1Span8_25 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_25_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_6_valid : leaf_adv350B1Span8_25_6.Valid model_adv350B1Span8_25 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_25_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_7_valid : leaf_adv350B1Span8_25_7.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_25_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_8_valid : leaf_adv350B1Span8_25_8.Valid model_adv350B1Span8_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_25_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_9_valid : leaf_adv350B1Span8_25_9.Valid model_adv350B1Span8_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B1Span8_25_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_10_valid : leaf_adv350B1Span8_25_10.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B1Span8_25_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_11_valid : leaf_adv350B1Span8_25_11.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B1Span8_25_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_12_valid : leaf_adv350B1Span8_25_12.Valid model_adv350B1Span8_25 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B1Span8_25_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_13_valid : leaf_adv350B1Span8_25_13.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B1Span8_25_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_14_valid : leaf_adv350B1Span8_25_14.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B1Span8_25_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_15_valid : leaf_adv350B1Span8_25_15.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B1Span8_25_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_16_valid : leaf_adv350B1Span8_25_16.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_25_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_17_valid : leaf_adv350B1Span8_25_17.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B1Span8_25_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_25_18_valid : leaf_adv350B1Span8_25_18.Valid model_adv350B1Span8_25 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B1Span8_25_18 (by decide +kernel)

private theorem valid_adv350B1Span8_25 : tree_adv350B1Span8_25.Valid model_adv350B1Span8_25 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_25_0_valid,leaf_adv350B1Span8_25_1_valid⟩,leaf_adv350B1Span8_25_2_valid⟩,leaf_adv350B1Span8_25_3_valid⟩,leaf_adv350B1Span8_25_4_valid⟩,leaf_adv350B1Span8_25_5_valid⟩,leaf_adv350B1Span8_25_6_valid⟩,leaf_adv350B1Span8_25_7_valid⟩,leaf_adv350B1Span8_25_8_valid⟩,⟨leaf_adv350B1Span8_25_9_valid,⟨leaf_adv350B1Span8_25_10_valid,leaf_adv350B1Span8_25_11_valid⟩⟩⟩,⟨⟨leaf_adv350B1Span8_25_12_valid,⟨leaf_adv350B1Span8_25_13_valid,leaf_adv350B1Span8_25_14_valid⟩⟩,⟨⟨leaf_adv350B1Span8_25_15_valid,leaf_adv350B1Span8_25_16_valid⟩,⟨leaf_adv350B1Span8_25_17_valid,leaf_adv350B1Span8_25_18_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_25 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_25.orders model_adv350B1Span8_25.signs := by
    simpa only [model_adv350B1Span8_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_25.orders model_adv350B1Span8_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_25.orders model_adv350B1Span8_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_25.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_21_1_valid
    · exact cap_adv350B1Span8_25_1_valid
    · exact cap_adv350B1Span8_25_2_valid
    · exact cap_adv350B1Span8_25_3_valid
    · exact cap_adv350B1Span8_25_4_valid
    · exact cap_adv350B1Span8_25_5_valid
    · exact cap_adv350B1Span8_25_6_valid
    · exact cap_adv350B1Span8_25_7_valid
    · exact cap_adv350B1Span8_23_1_valid
    · exact cap_adv350B1Span8_22_5_valid
    · exact cap_adv350B1Span8_22_2_valid
    · exact cap_adv350B1Span8_21_2_valid
    · exact cap_adv350B1Span8_21_0_valid
    · exact cap_adv350B1Span8_23_6_valid
  have hExtra : model_adv350B1Span8_25.extra.eval (chartPoint p X)≤model_adv350B1Span8_25.extra.bound := by
    simp only [model_adv350B1Span8_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_25.signs i (model_adv350B1Span8_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_25 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_25 valid_adv350B1Span8_25
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,true],![true,true,true]],![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![true,false,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_21 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_22 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_23 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_24 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_25 p ha hb X h

#print axioms solution
