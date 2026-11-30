-- Prove2me | solution 1 for Hlawka350.advB1Span8p26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:21:01.055867+00:00
-- url     : https://prove2.me/submissions/e8617aad-19d3-48a6-8837-21166820afef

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
private def cap_adv350B1Span8_78_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_78_0_valid : cap_adv350B1Span8_78_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_78_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_78_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_78_1_valid : cap_adv350B1Span8_78_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_78_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_78_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_78_2_valid : cap_adv350B1Span8_78_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_78_2) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_78_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_78_3_valid : cap_adv350B1Span8_78_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_78_3) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_78_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_78_4_valid : cap_adv350B1Span8_78_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_78_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_78 : ChartReplay 64 25 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 32544687835600776947851043888316138270706559945256391015620161281554352457611752014751874610309394776587248432132466825297372867954316053062805476905445596836099195125266761312782596805656959350081687368515184691268256724166516996863199323007426465968983951183839190646817064873483686587811136029307901173637957762847249545972189898041057035231320482249498172791058172530797424479125263522661037303493505581460952567697909343439402237157843749429924470847951687975728298196041386831351003354564801448651235722114114929108297812535902276931203499534614311951764392423012862520705213387576084622429087341023551122660298874902608563455514406402657187 j.val
  caps := ![cap_adv350B1Span8_78_0,cap_adv350B1Span8_78_1,cap_adv350B1Span8_78_2,cap_adv350B1Span8_78_3,cap_adv350B1Span8_78_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_78_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4124677108699679583374097251118742777361822342871236458518387787728847398902633029166930707973004250691598969033198772412434364334858940355170856962118067974578287310167192186850151785272123845073130045086649010103408618482068776710044180189118720 (-475066772609117397/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_78_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3828563897717419373914871224333237202207615901278389133716808941798364450181257224019295192449848895105025785120808862740716338333160491894975930515650217706772065600211091058653830869020917205408476112277342643705375330174185836886136608155107458 (-110240356398693021/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_78_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3924923322193103434315106287660409513303452358632116533476858655894129036056815466172448133108049905433980564710150292153177031794616962051620193472561022879773971156776526527777716448074079775012654461251566924334502271571549667931718459176411264 (-45205979628881673/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_78_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4078972141459033968355834193513377390563180147852634981401599767679668499056111563199190826561228879606807065332168337711859764699729438356135321632011866912531063241019149905270964367499339339762910197057537384473330510816607235924573093539332228 (-46980261919055553/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_78_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4071399777568695211457627552368876540829913800712907610936063356790143677907301634857683712839712501557243555621561120595562130565605578410720119580184752167998732240202701049118494100812759798885263817434038552312862027075528927023198554173948042 (-14654076991063989/3125000000000000:ℚ) true)

private def tree_adv350B1Span8_78 : ChartTree 25 5 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B1Span8_78_0)
          (.leaf leaf_adv350B1Span8_78_1))
        (.leaf leaf_adv350B1Span8_78_2))
      (.leaf leaf_adv350B1Span8_78_3))
    (.leaf leaf_adv350B1Span8_78_4)

private theorem support_adv350B1Span8_78 : ∀ j, ((model_adv350B1Span8_78.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_78_0_valid : leaf_adv350B1Span8_78_0.Valid model_adv350B1Span8_78 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_78) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B1Span8_78_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_78_1_valid : leaf_adv350B1Span8_78_1.Valid model_adv350B1Span8_78 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_78) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B1Span8_78_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_78_2_valid : leaf_adv350B1Span8_78_2.Valid model_adv350B1Span8_78 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_78) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B1Span8_78_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_78_3_valid : leaf_adv350B1Span8_78_3.Valid model_adv350B1Span8_78 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_78) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_78_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_78_4_valid : leaf_adv350B1Span8_78_4.Valid model_adv350B1Span8_78 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_78) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_78_4 (by decide +kernel)

private theorem valid_adv350B1Span8_78 : tree_adv350B1Span8_78.Valid model_adv350B1Span8_78 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_78_0_valid,leaf_adv350B1Span8_78_1_valid⟩,leaf_adv350B1Span8_78_2_valid⟩,leaf_adv350B1Span8_78_3_valid⟩,leaf_adv350B1Span8_78_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_78 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_78.orders model_adv350B1Span8_78.signs := by
    simpa only [model_adv350B1Span8_78,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_78.orders model_adv350B1Span8_78.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_78.orders model_adv350B1Span8_78.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_78.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_78_0_valid
    · exact cap_adv350B1Span8_78_1_valid
    · exact cap_adv350B1Span8_78_2_valid
    · exact cap_adv350B1Span8_78_3_valid
    · exact cap_adv350B1Span8_78_4_valid
  have hExtra : model_adv350B1Span8_78.extra.eval (chartPoint p X)≤model_adv350B1Span8_78.extra.bound := by
    simp only [model_adv350B1Span8_78,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_78.signs i (model_adv350B1Span8_78.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_78 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_78,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_78 valid_adv350B1Span8_78

private def model_adv350B1Span8_79 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 804635820175063821425823931983347484202273906114845198141052024412860803291100731598258948145591651979140682678263886225028873312 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_79_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 15 915719323148838745789765072869691468420175393301416770472934257646431960858106966352666532070549508434787393389849980444837959528825424554029065705188078035071642825441937375623629909265508871814625209214280046311083837094696362018 (-296870377740557622339/62500000000000000000:ℚ) true)

private def tree_adv350B1Span8_79 : ChartTree 5 0 :=
  .leaf leaf_adv350B1Span8_79_0

private theorem support_adv350B1Span8_79 : ∀ j, ((model_adv350B1Span8_79.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_79_0_valid : leaf_adv350B1Span8_79_0.Valid model_adv350B1Span8_79 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_79) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_79_0 (by decide +kernel)

private theorem valid_adv350B1Span8_79 : tree_adv350B1Span8_79.Valid model_adv350B1Span8_79 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_79_0_valid

theorem middlePrimal_replay_adv350B1Span8_79 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_79.orders model_adv350B1Span8_79.signs := by
    simpa only [model_adv350B1Span8_79,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_79.orders model_adv350B1Span8_79.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_79.orders model_adv350B1Span8_79.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_79.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_79.extra.eval (chartPoint p X)≤model_adv350B1Span8_79.extra.bound := by
    simp only [model_adv350B1Span8_79,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_79.signs i (model_adv350B1Span8_79.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_79 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_79,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_79 valid_adv350B1Span8_79

private def model_adv350B1Span8_80 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 44101933128733608138501009913165591861175047426771945708041574997112144323998835040990471058383836660176086917726769822830443313029494812992461044823555168 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B1Span8_80_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4118213875241297413315941867859998833754099859087049584103706092387660973505002511816895641031740480211704903780716179716377562405392201857767180850003754035870482368632641971328662921388288282438107926252685502052515398884157352087971343744561186 (-237161177566999431/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_80 : ChartTree 6 0 :=
  .leaf leaf_adv350B1Span8_80_0

private theorem support_adv350B1Span8_80 : ∀ j, ((model_adv350B1Span8_80.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_80_0_valid : leaf_adv350B1Span8_80_0.Valid model_adv350B1Span8_80 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_80) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B1Span8_80_0 (by decide +kernel)

private theorem valid_adv350B1Span8_80 : tree_adv350B1Span8_80.Valid model_adv350B1Span8_80 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B1Span8_80_0_valid

theorem middlePrimal_replay_adv350B1Span8_80 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_80.orders model_adv350B1Span8_80.signs := by
    simpa only [model_adv350B1Span8_80,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_80.orders model_adv350B1Span8_80.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_80.orders model_adv350B1Span8_80.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_80.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B1Span8_80.extra.eval (chartPoint p X)≤model_adv350B1Span8_80.extra.bound := by
    simp only [model_adv350B1Span8_80,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_80.signs i (model_adv350B1Span8_80.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_80 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_80,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_80 valid_adv350B1Span8_80
private def cap_adv350B1Span8_81_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_81_0_valid : cap_adv350B1Span8_81_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_81_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_81_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_81_3_valid : cap_adv350B1Span8_81_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_81_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_81 : ChartReplay 64 27 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 115221731939500099084893783703990929964037201676924992393944113228410926274293464591917384627034792751667588998793575548964319926971183664866109343352519322844666399197441338605990203220276978354221578973001679389085946138462187648889768414939521803797495734634493464161335746779444779351647666165479631200770784551266101042254038166020687085429632501015040747417445633601895750984920428125344159407811285773584807254589255930336166717237931149466065161332432063041499780077301795938871552019340876030448105196864623565284309637624175503219789632940523994454686473043073070545959646486494701211785500309703905858678846954428522585786285013331987339440322006206759860355435717973952024102083470822306 j.val
  caps := ![cap_adv350B1Span8_81_0,cap_adv350B1Span8_78_0,cap_adv350B1Span8_78_3,cap_adv350B1Span8_81_3,cap_adv350B1Span8_78_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_81_0 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4124143980108225835333356210625433784380788127109716527086714537217397731279577325076687535383829820851730880975788079704080594165250767995711277872708345362919275521954008799994173907145879866096266983934870656204571215671085529325931101198983298 (-237502686832598943/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_81_1 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3981817738590748837282135175494180037884405591905789582450584853733504582004206637107129738186742888691688943493652164485311915063301047099540166380491858115862973458969037148554789800830324644063039518278753551063117027023557706395709628389097600 (-458612696360866491/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_81_2 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 4065952504668728432578328176687870200487449289926269001771929572163766358526102178064932585455392264653579240725354977630317931268358830903991336011568742381724333524933605605230274116605036197638092432276906929985640421730863540794973485133471874 (-117075767346184604301/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_81_3 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3838690189276346057148199982640171735273632927561899792350891426946781264131825893124100942987230945342051926245422485883342827673629703228219313053031172880176272368486123947765574557314330728614707432114902064893528074015230821269238128122736770 (-27632984032235991/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_81_4 : ReplayLeaf 27 5 := (decodeReplayLeaf 16 3924671656742125886950287857999238891140404872701592557779388776299956574975398910755332512795330064458003716265448090106610117848134743895560470144162429421462305174865366545894645477947837084650062533590117844091864544477284708744707282168529026 (-226015400150650149/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_81 : ChartTree 27 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B1Span8_81_0)
          (.leaf leaf_adv350B1Span8_81_1))
        (.leaf leaf_adv350B1Span8_81_2))
      (.leaf leaf_adv350B1Span8_81_3))
    (.leaf leaf_adv350B1Span8_81_4)

private theorem support_adv350B1Span8_81 : ∀ j, ((model_adv350B1Span8_81.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_81_0_valid : leaf_adv350B1Span8_81_0.Valid model_adv350B1Span8_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B1Span8_81_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_81_1_valid : leaf_adv350B1Span8_81_1.Valid model_adv350B1Span8_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_81_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_81_2_valid : leaf_adv350B1Span8_81_2.Valid model_adv350B1Span8_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_81_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_81_3_valid : leaf_adv350B1Span8_81_3.Valid model_adv350B1Span8_81 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_81) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_81_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_81_4_valid : leaf_adv350B1Span8_81_4.Valid model_adv350B1Span8_81 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_81) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_81_4 (by decide +kernel)

private theorem valid_adv350B1Span8_81 : tree_adv350B1Span8_81.Valid model_adv350B1Span8_81 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_81_0_valid,leaf_adv350B1Span8_81_1_valid⟩,leaf_adv350B1Span8_81_2_valid⟩,leaf_adv350B1Span8_81_3_valid⟩,leaf_adv350B1Span8_81_4_valid⟩

theorem middlePrimal_replay_adv350B1Span8_81 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_81.orders model_adv350B1Span8_81.signs := by
    simpa only [model_adv350B1Span8_81,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_81.orders model_adv350B1Span8_81.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_81.orders model_adv350B1Span8_81.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_81.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_81_0_valid
    · exact cap_adv350B1Span8_78_0_valid
    · exact cap_adv350B1Span8_78_3_valid
    · exact cap_adv350B1Span8_81_3_valid
    · exact cap_adv350B1Span8_78_4_valid
  have hExtra : model_adv350B1Span8_81.extra.eval (chartPoint p X)≤model_adv350B1Span8_81.extra.bound := by
    simp only [model_adv350B1Span8_81,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_81.signs i (model_adv350B1Span8_81.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_81 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_81,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_81 valid_adv350B1Span8_81
private def cap_adv350B1Span8_82_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_82_1_valid : cap_adv350B1Span8_82_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_82_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_82_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_82_2_valid : cap_adv350B1Span8_82_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_82_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_82_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_82_3_valid : cap_adv350B1Span8_82_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_82_3) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_82_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_82_4_valid : cap_adv350B1Span8_82_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_82_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_82_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_82_5_valid : cap_adv350B1Span8_82_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_82_5) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_82 : ChartReplay 64 55 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 26498769944353564758499382322951877488271911667835906195217418035462149130059493873183996525776095230440364626963028571316423888592761758976108150240790311215899657884301666146589606274646731606812815992682771177077912258877177427041735371938197490795203815417052086910519951641374303560537331126118349503820439084517462132060446718195989778159803594861982148637785405719153472075369073727658088898803064782180102578006822568867476589899555220789305631754376104235703101842196434856996115510237320535135137552835313994836263741905258953529780960178849507323122895836262080478819260140004246129244498569128977405041608619414195269807273446541140771702957959838949465070523545281187257604043666643818118340042954333356487780430625376152259894190205904760385283316552725320080661856813876308851549172361463058147489010558335010277571464901482384898667781298251322438144895721888454660538838904579008836307562744026933486090630906689382599125507179517317278605528607502300536815868603898265622342175605679027030775852216977450384944446725352383264012246066006888675029037989237850772951794711395060874874528169712374103852190241783273397749250542460944604577735875696781234353934044389430037806815664373186260864554779523340347262345866454620383345931751427533243293941366177438654704942699588670957366422156614849754853590917089591071469890830698573110271449074737673358623607484609354542491477919940124287455614863014528813987 j.val
  caps := ![cap_adv350B1Span8_78_0,cap_adv350B1Span8_82_1,cap_adv350B1Span8_82_2,cap_adv350B1Span8_82_3,cap_adv350B1Span8_82_4,cap_adv350B1Span8_82_5,cap_adv350B1Span8_78_3,cap_adv350B1Span8_78_4,cap_adv350B1Span8_81_0,cap_adv350B1Span8_81_3,cap_adv350B1Span8_78_1,cap_adv350B1Span8_78_2]
  extra := asRow 0 0

private def leaf_adv350B1Span8_82_0 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4123189047510029839817029111374112449072124618294303030321291782324818358700752588855761074698090795408511743730774682286934182294682421106999323909958879493591320003116951584836218350666306761238644528419966557942122698859837058272505939447726208 (-94979077043945709/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_1 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4104146761105607795580088969797937932182861407320189791162873477001273579748138009965026850482523150478630788570442557436115505961768298748216589900005836086716632905493676005999601192459735277752761070492113198850179787153327534352812894918881410 (-7385971081138353/1562500000000000:ℚ) true)
private def leaf_adv350B1Span8_82_2 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3988270266760336004667571759082363372358895144880447404995470947764516695815355955721782917343952786493388383967001642477699727131699320668992122144504548091548254868341308988889996409087380576854305921467709738146739041799626549526850806853591168 (-459355879463301621/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_3 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4095137518245776356713592794048650920970223566554341227716867028449315173566507826329047897259745979105255534194074308540970938246277252764880719801278423172778825848362852800715338989834644310195463260672635885461207359553105406745824140653686914 (-94332898638657423/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_4 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3773115528809110762543782751738005908345370677863567665064893136206868331145453350149067097242543526432262416544988901801826569503701086064263789971030548495017571215691352608124783984438241128935437399851769391745615088368407615043792068785602688 (-86915011824353583/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_5 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3361566954311404161466280296565249935364483841418636884580960381067077304804502751437438086638090095363289597916455840806904917981977182553523723041011158380292823446661242670206291860360703616601595336852467344994965617839675097136298119807864962 (-77434850810619921/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_6 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4058549758395525495522751968631449247387612375774453952548261173874313041982396621566139636761963138820090576675896107157643077731413409324677350517080801418490567488436962048553763314153889815405767976207257200530140937799405376640557588379287682 (-467450437133638707/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_7 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4038242190205532812554643946466722270884419494387709680478305383997275174691895945727821790670812135666546655129432396976886286767748792347566714638887065519559563100117710528774727004953516257954097309361059499427596323977681666944114240163266690 (-116277868876741851/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_8 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4063611484617228481246625227287545493841456511335715926390505026910260446312165700267583148695035072407535901476442523152912321651447478391348003232450317281135457823533441247162345921092973174142972465126393612045092685195618699731555818478657666 (-93606685821009171/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_9 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3544169513725495352513210421405850494810540381840989525989190089360925735840697831662591786513196974182116022779237606906909167661622217425936278784077370728556711407184020083008291954087433069668907747568162511689348884235281143429764908752523394 (-588027492870973830729/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_82_10 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4061193808446682555894821173601165975365328072958340460618051192331375233605103256183708815737733959047207758759823057254155555264768938240793030700198791778157333186854109269282635764065278096136063738505836161191290372291102862790189045461811328 (-467754967604142303/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_82 : ChartTree 55 12 :=
  .split 1 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.leaf leaf_adv350B1Span8_82_0)
                    (.leaf leaf_adv350B1Span8_82_1))
                  (.leaf leaf_adv350B1Span8_82_2))
                (.leaf leaf_adv350B1Span8_82_3))
              (.leaf leaf_adv350B1Span8_82_4))
            (.leaf leaf_adv350B1Span8_82_5))
          (.leaf leaf_adv350B1Span8_82_6))
        (.leaf leaf_adv350B1Span8_82_7))
      (.split 1 false
        (.leaf leaf_adv350B1Span8_82_8)
        (.leaf leaf_adv350B1Span8_82_9)))
    (.leaf leaf_adv350B1Span8_82_10)

private theorem support_adv350B1Span8_82 : ∀ j, ((model_adv350B1Span8_82.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_82_0_valid : leaf_adv350B1Span8_82_0.Valid model_adv350B1Span8_82 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_82_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_1_valid : leaf_adv350B1Span8_82_1.Valid model_adv350B1Span8_82 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_82_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_2_valid : leaf_adv350B1Span8_82_2.Valid model_adv350B1Span8_82 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_82_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_3_valid : leaf_adv350B1Span8_82_3.Valid model_adv350B1Span8_82 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_82_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_4_valid : leaf_adv350B1Span8_82_4.Valid model_adv350B1Span8_82 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_82_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_5_valid : leaf_adv350B1Span8_82_5.Valid model_adv350B1Span8_82 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_82_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_6_valid : leaf_adv350B1Span8_82_6.Valid model_adv350B1Span8_82 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_82_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_7_valid : leaf_adv350B1Span8_82_7.Valid model_adv350B1Span8_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv350B1Span8_82_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_8_valid : leaf_adv350B1Span8_82_8.Valid model_adv350B1Span8_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350B1Span8_82_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_9_valid : leaf_adv350B1Span8_82_9.Valid model_adv350B1Span8_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350B1Span8_82_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_82_10_valid : leaf_adv350B1Span8_82_10.Valid model_adv350B1Span8_82 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_82) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_82_10 (by decide +kernel)

private theorem valid_adv350B1Span8_82 : tree_adv350B1Span8_82.Valid model_adv350B1Span8_82 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_82_0_valid,leaf_adv350B1Span8_82_1_valid⟩,leaf_adv350B1Span8_82_2_valid⟩,leaf_adv350B1Span8_82_3_valid⟩,leaf_adv350B1Span8_82_4_valid⟩,leaf_adv350B1Span8_82_5_valid⟩,leaf_adv350B1Span8_82_6_valid⟩,leaf_adv350B1Span8_82_7_valid⟩,⟨leaf_adv350B1Span8_82_8_valid,leaf_adv350B1Span8_82_9_valid⟩⟩,leaf_adv350B1Span8_82_10_valid⟩

theorem middlePrimal_replay_adv350B1Span8_82 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_82.orders model_adv350B1Span8_82.signs := by
    simpa only [model_adv350B1Span8_82,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_82.orders model_adv350B1Span8_82.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_82.orders model_adv350B1Span8_82.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_82.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_78_0_valid
    · exact cap_adv350B1Span8_82_1_valid
    · exact cap_adv350B1Span8_82_2_valid
    · exact cap_adv350B1Span8_82_3_valid
    · exact cap_adv350B1Span8_82_4_valid
    · exact cap_adv350B1Span8_82_5_valid
    · exact cap_adv350B1Span8_78_3_valid
    · exact cap_adv350B1Span8_78_4_valid
    · exact cap_adv350B1Span8_81_0_valid
    · exact cap_adv350B1Span8_81_3_valid
    · exact cap_adv350B1Span8_78_1_valid
    · exact cap_adv350B1Span8_78_2_valid
  have hExtra : model_adv350B1Span8_82.extra.eval (chartPoint p X)≤model_adv350B1Span8_82.extra.bound := by
    simp only [model_adv350B1Span8_82,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_82.signs i (model_adv350B1Span8_82.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_82 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_82,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_82 valid_adv350B1Span8_82
private def model_adv350B1Span8_83 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 33465410799959739521871017759784323071041906595878322100261606219050510167711313316400298957674114283130661836504343914333160210601766921551422539313267642983317138224586606486431233237762072787471579986729256616272085763672378711740535678280710525209996335151336117453652735935834789481924454016804282792340487060843039670633769993387845031987442979389728980690984769226643560067229953371128763295416041153995851798059633568374664652061792 j.val
  caps := ![cap_adv350B1Span8_81_0,cap_adv350B1Span8_78_0,cap_adv350B1Span8_78_3,cap_adv350B1Span8_78_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_83_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4111756736764856804213012204647841502375256775545749158415596556030063346586450640072391227876697298310028088079545384874635964041086088853638656680346792171274228641361859584929374778536421162490748784087007927711606706242222421437863616056496258 (-59197330808133297/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_83_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3949001287887850731596385378059656063827271460459426924207420764637414794834051349767840242824544543780441824712836489764321931737984822359308993540142337290717068230835938250755285165783297863317281359675632862402421920944851708363278156518363266 (-454833005749380423/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_83_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3805388484241868026271457289457695184549531207318421094428723676055056889979843684041277792660816027940283831000251682314582830332213703049420513435462037482469589576934894877774138497188766654762691600440982675784544584107848844295372398621159554 (-21914608028643906639/5000000000000000000:ℚ) true)

private def tree_adv350B1Span8_83 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B1Span8_83_0)
      (.leaf leaf_adv350B1Span8_83_1))
    (.leaf leaf_adv350B1Span8_83_2)

private theorem support_adv350B1Span8_83 : ∀ j, ((model_adv350B1Span8_83.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_83_0_valid : leaf_adv350B1Span8_83_0.Valid model_adv350B1Span8_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_83_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_83_1_valid : leaf_adv350B1Span8_83_1.Valid model_adv350B1Span8_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_83_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_83_2_valid : leaf_adv350B1Span8_83_2.Valid model_adv350B1Span8_83 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_83) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_83_2 (by decide +kernel)

private theorem valid_adv350B1Span8_83 : tree_adv350B1Span8_83.Valid model_adv350B1Span8_83 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_83_0_valid,leaf_adv350B1Span8_83_1_valid⟩,leaf_adv350B1Span8_83_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_83 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_83.orders model_adv350B1Span8_83.signs := by
    simpa only [model_adv350B1Span8_83,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_83.orders model_adv350B1Span8_83.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_83.orders model_adv350B1Span8_83.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_83.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_81_0_valid
    · exact cap_adv350B1Span8_78_0_valid
    · exact cap_adv350B1Span8_78_3_valid
    · exact cap_adv350B1Span8_78_4_valid
  have hExtra : model_adv350B1Span8_83.extra.eval (chartPoint p X)≤model_adv350B1Span8_83.extra.bound := by
    simp only [model_adv350B1Span8_83,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_83.signs i (model_adv350B1Span8_83.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_83 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_83,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_83 valid_adv350B1Span8_83
private def cap_adv350B1Span8_84_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_84_0_valid : cap_adv350B1Span8_84_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_84_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_84 : ChartReplay 64 18 2 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 2462003896834948676191766859557409118063955294277275489562129108391356708157123149588758966305894577937575861406554101102650388027882828681588563831220612010149221613957452092414736009817413803549657512669074176104628787715241479179844347257873610823867837304265255271101256972759022149576494874587405919491528222937826222370154083365090209071144571739820784644505907505139451534438391050988706642304638619363382769374893752571693549956235977410050218716997901810784 j.val
  caps := ![cap_adv350B1Span8_84_0,cap_adv350B1Span8_78_2]
  extra := asRow 0 0

private def leaf_adv350B1Span8_84_0 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 4119033728453364523652168397798054926183497738761133531163285805110996508624508898352882860137441181534137480320738078864162558982496396370853403776191137462051126513493440718070571357004344430208594749380998436154643534590657820273874632277983360 (-474416784832000269/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_84_1 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 4086413411143745689784094967342199761535572986632460188500558555222688265338570743689682230882330165305448757979410581999998001051112706334790358593826900188486537144660735096116605287224934669435507778670884581185005007294634520270096655284662400 (-58832460167781374259/12500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_84_2 : ReplayLeaf 18 2 := (decodeReplayLeaf 16 3286841225442982910616542966009915468141487497128629359371559740376208739944829741506950916686922831713666233872980609743884884897259031098348120764903135842940194773751419022588091227338304011318793886798806573943754095756758546456303041337155712 (-118714134171321363/25000000000000000:ℚ) true)

private def tree_adv350B1Span8_84 : ChartTree 18 2 :=
  .split 1 false
    (.leaf leaf_adv350B1Span8_84_0)
    (.split 2 false
      (.leaf leaf_adv350B1Span8_84_1)
      (.leaf leaf_adv350B1Span8_84_2))

private theorem support_adv350B1Span8_84 : ∀ j, ((model_adv350B1Span8_84.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_84_0_valid : leaf_adv350B1Span8_84_0.Valid model_adv350B1Span8_84 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_84) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350B1Span8_84_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_84_1_valid : leaf_adv350B1Span8_84_1.Valid model_adv350B1Span8_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv350B1Span8_84_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_84_2_valid : leaf_adv350B1Span8_84_2.Valid model_adv350B1Span8_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true) leaf_adv350B1Span8_84_2 (by decide +kernel)

private theorem valid_adv350B1Span8_84 : tree_adv350B1Span8_84.Valid model_adv350B1Span8_84 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B1Span8_84_0_valid,⟨leaf_adv350B1Span8_84_1_valid,leaf_adv350B1Span8_84_2_valid⟩⟩

theorem middlePrimal_replay_adv350B1Span8_84 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_84.orders model_adv350B1Span8_84.signs := by
    simpa only [model_adv350B1Span8_84,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_84.orders model_adv350B1Span8_84.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_84.orders model_adv350B1Span8_84.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_84.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_84_0_valid
    · exact cap_adv350B1Span8_78_2_valid
  have hExtra : model_adv350B1Span8_84.extra.eval (chartPoint p X)≤model_adv350B1Span8_84.extra.bound := by
    simp only [model_adv350B1Span8_84,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_84.signs i (model_adv350B1Span8_84.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_84 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_84,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_84 valid_adv350B1Span8_84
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
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_78 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_79 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_80 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_81 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_82 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_83 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_84 p ha hb X h

#print axioms solution
