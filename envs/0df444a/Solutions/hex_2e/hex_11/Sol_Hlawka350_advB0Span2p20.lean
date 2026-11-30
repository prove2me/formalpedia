-- Prove2me | solution 1 for Hlawka350.advB0Span2p20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:52:42.501634+00:00
-- url     : https://prove2.me/submissions/af23a2a0-d319-4aa5-ae77-900da63ef533

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩

private def model_adv350B0Span2_53 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 250918748295702604685724128766497243234924929260175373934354928042087935055960 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_53_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4009864136609520723317772343728575391515717515295532506159778465879868925424461735852404912273966818967266481117962499984943255710972354965294980552468659736576614358037640061933906432230227523316582774308536311130567243600941684056149782631272482 (-1154607483489960813/250000000000000000:ℚ) true)

private def tree_adv350B0Span2_53 : ChartTree 3 0 :=
  .leaf leaf_adv350B0Span2_53_0

private theorem support_adv350B0Span2_53 : ∀ j, ((model_adv350B0Span2_53.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_53_0_valid : leaf_adv350B0Span2_53_0.Valid model_adv350B0Span2_53 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_53) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_53_0 (by decide +kernel)

private theorem valid_adv350B0Span2_53 : tree_adv350B0Span2_53.Valid model_adv350B0Span2_53 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_53_0_valid

theorem middlePrimal_replay_adv350B0Span2_53 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_53.orders model_adv350B0Span2_53.signs := by
    simpa only [model_adv350B0Span2_53,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_53.orders model_adv350B0Span2_53.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_53.orders model_adv350B0Span2_53.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_53.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_53.extra.eval (chartPoint p X)≤model_adv350B0Span2_53.extra.bound := by
    simp only [model_adv350B0Span2_53,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_53.signs i (model_adv350B0Span2_53.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_53 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_53,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_53 valid_adv350B0Span2_53
private def cap_adv350B0Span2_54_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_54_0_valid : cap_adv350B0Span2_54_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_54_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_54_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_54_1_valid : cap_adv350B0Span2_54_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_54_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_54_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_54_2_valid : cap_adv350B0Span2_54_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_54_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_54_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_54_3_valid : cap_adv350B0Span2_54_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_54_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_54_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_54_4_valid : cap_adv350B0Span2_54_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_54_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_54 : ChartReplay 64 16 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 221119869586852759302710726567313857606556524872129432126538332037427332316222094953087856704460235095961592537642181002403295980141364311757753261585238087292030313529902229845965522871154623280947127614889111622925135393948522882810137117149518828609346106379553285030030183036755522256721421289786568482063991321164239902397833655677194501464362678027286564854221387608348365289373070007837494649542367777069144 j.val
  caps := ![cap_adv350B0Span2_54_0,cap_adv350B0Span2_54_1,cap_adv350B0Span2_54_2,cap_adv350B0Span2_54_3,cap_adv350B0Span2_54_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_54_0 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 4027961857094435234826938877048875458462413731483616402197336764854077030176906826558986260620858350763924034912362697926197185255921666592414245031085869819551496392419250532884069903942602629519487223805834328176878032684889362366235938233786500 (-2319637126790361339/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_54_1 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3994329564406900433510127614695409571346513923292372454990944813471632354878833934329588424824293435582805264464993721515943855286590174037422983534222628562617264747568906610873506319511402794346643411578679518052107712943322504842547358545838338 (-2300268875618648033469/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_54_2 : ReplayLeaf 16 5 := (decodeReplayLeaf 16 3202159317524467768693154670443886993279861126888247977500967768348757259944622352797373367113642719262163134691898933090033298932484036113997493519049185756043908535893369419429647533195307202036743289591104042464273502119824873157614424900600068 (-1159818085335956728161/250000000000000000000:ℚ) true)

private def tree_adv350B0Span2_54 : ChartTree 16 5 :=
  .split 2 false
    (.leaf leaf_adv350B0Span2_54_0)
    (.split 0 true
      (.leaf leaf_adv350B0Span2_54_1)
      (.leaf leaf_adv350B0Span2_54_2))

private theorem support_adv350B0Span2_54 : ∀ j, ((model_adv350B0Span2_54.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_54_0_valid : leaf_adv350B0Span2_54_0.Valid model_adv350B0Span2_54 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_54) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv350B0Span2_54_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_54_1_valid : leaf_adv350B0Span2_54_1.Valid model_adv350B0Span2_54 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_54) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false) leaf_adv350B0Span2_54_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_54_2_valid : leaf_adv350B0Span2_54_2.Valid model_adv350B0Span2_54 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_54) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_adv350B0Span2_54_2 (by decide +kernel)

private theorem valid_adv350B0Span2_54 : tree_adv350B0Span2_54.Valid model_adv350B0Span2_54 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B0Span2_54_0_valid,⟨leaf_adv350B0Span2_54_1_valid,leaf_adv350B0Span2_54_2_valid⟩⟩

theorem middlePrimal_replay_adv350B0Span2_54 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_54.orders model_adv350B0Span2_54.signs := by
    simpa only [model_adv350B0Span2_54,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_54.orders model_adv350B0Span2_54.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_54.orders model_adv350B0Span2_54.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_54.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_54_0_valid
    · exact cap_adv350B0Span2_54_1_valid
    · exact cap_adv350B0Span2_54_2_valid
    · exact cap_adv350B0Span2_54_3_valid
    · exact cap_adv350B0Span2_54_4_valid
  have hExtra : model_adv350B0Span2_54.extra.eval (chartPoint p X)≤model_adv350B0Span2_54.extra.bound := by
    simp only [model_adv350B0Span2_54,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_54.signs i (model_adv350B0Span2_54.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_54 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_54,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_54 valid_adv350B0Span2_54
private def cap_adv350B0Span2_55_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_55_0_valid : cap_adv350B0Span2_55_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_55_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_55_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_55_1_valid : cap_adv350B0Span2_55_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_55_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_55_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_55_3_valid : cap_adv350B0Span2_55_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_55_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_55 : ChartReplay 64 27 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 460752868524111397376817734755475740098383418826654782987131653953266604421101321748918163374784620940930612516410760415792460042670764782534515320526551830017078031157646209000945769264070031866173191924861300379698392947123798427397521163526882344374062318358820456581816000909726309374064363529412779194938313450729077236601559805654835986929185358495226368108748982952529841885782272748475381579507654653810171029559748817709676133715466048054309639067666804802899902209340344027252356959594044176332485274885302468322263211811704830527547904542228433750324246541171552751138847881496722102416110788742440572254631385471456975867736990114317928423268468297172345201168797592475276173331309260714 j.val
  caps := ![cap_adv350B0Span2_55_0,cap_adv350B0Span2_55_1,cap_adv350B0Span2_54_4,cap_adv350B0Span2_55_3,cap_adv350B0Span2_54_0,cap_adv350B0Span2_54_3]
  extra := asRow 0 0

private def leaf_adv350B0Span2_55_0 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 4027536120001054462050113165972035662125301303528959270037805378019404764317740714153923632427416188314642520626889982416019489422341786430142635746278035786136244914196165436104717186820916703004981144219891126191289815741436755082439877475795200 (-579848005396340919/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_55_1 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3586724677648409072266294130837214438075302048088512525539945624903881740201220794045400942394624860724545786397107355673991750730674596781075125449311215632909399881314045926582437066220235968905582720004295283592165948732269204450082981904744704 (-1032767941170812067/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_55_2 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3339885723054376003771193030370615777467166347301156153602014466258056795472987935284485212926425374423083474898464723131568015043094074256310315002570662885216110243853660028861196294617385539768387724305389154106845679298754865859879173358026882 (-1202115852351423/312500000000000:ℚ) true)
private def leaf_adv350B0Span2_55_3 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3733894919088197115582753457880412870829865100060664176651834223203955688413631249310145390005763946041310351102892815074208176071026460453357346069298412346436466475158732096914874106974270448890066724884690930059906546561536731179889662211768450 (-537572202851397969/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_55_4 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3833666908325358538955600263732924178662709229463007227921161953405999884119292554104977463343349035626434172114084439874519342279713368979004484688208604736576182283625331468971298719784465942348678638296168835864857175725313782048903617913147520 (-137984117701125663/31250000000000000:ℚ) true)
private def leaf_adv350B0Span2_55_5 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 3631251516135875952394146106942129789043653107015965591425373142626160816032015238868396956776620625741422489386754785148682904302043308069794283868548084367795140526658081867450610682506570317927941185397893152062451116880461486203536321481789572 (-1151743035421467623091/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_55_6 : ReplayLeaf 27 6 := (decodeReplayLeaf 16 4013335958139883208772537894884470633919856101588141039839633511303561831216515225499873313431465750133584797051789559232827239699176349763910647441534670017037030032988236934407112672754570372298429874965309040499676598878470662909009123393708166 (-462242869924145313/100000000000000000:ℚ) true)

private def tree_adv350B0Span2_55 : ChartTree 27 6 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv350B0Span2_55_0)
              (.leaf leaf_adv350B0Span2_55_1))
            (.leaf leaf_adv350B0Span2_55_2))
          (.leaf leaf_adv350B0Span2_55_3))
        (.leaf leaf_adv350B0Span2_55_4))
      (.leaf leaf_adv350B0Span2_55_5))
    (.leaf leaf_adv350B0Span2_55_6)

private theorem support_adv350B0Span2_55 : ∀ j, ((model_adv350B0Span2_55.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_55_0_valid : leaf_adv350B0Span2_55_0.Valid model_adv350B0Span2_55 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_55_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_55_1_valid : leaf_adv350B0Span2_55_1.Valid model_adv350B0Span2_55 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_55_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_55_2_valid : leaf_adv350B0Span2_55_2.Valid model_adv350B0Span2_55 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_55_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_55_3_valid : leaf_adv350B0Span2_55_3.Valid model_adv350B0Span2_55 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B0Span2_55_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_55_4_valid : leaf_adv350B0Span2_55_4.Valid model_adv350B0Span2_55 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B0Span2_55_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_55_5_valid : leaf_adv350B0Span2_55_5.Valid model_adv350B0Span2_55 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_55_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_55_6_valid : leaf_adv350B0Span2_55_6.Valid model_adv350B0Span2_55 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_55) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_55_6 (by decide +kernel)

private theorem valid_adv350B0Span2_55 : tree_adv350B0Span2_55.Valid model_adv350B0Span2_55 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_55_0_valid,leaf_adv350B0Span2_55_1_valid⟩,leaf_adv350B0Span2_55_2_valid⟩,leaf_adv350B0Span2_55_3_valid⟩,leaf_adv350B0Span2_55_4_valid⟩,leaf_adv350B0Span2_55_5_valid⟩,leaf_adv350B0Span2_55_6_valid⟩

theorem middlePrimal_replay_adv350B0Span2_55 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_55.orders model_adv350B0Span2_55.signs := by
    simpa only [model_adv350B0Span2_55,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_55.orders model_adv350B0Span2_55.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_55.orders model_adv350B0Span2_55.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_55.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_55_0_valid
    · exact cap_adv350B0Span2_55_1_valid
    · exact cap_adv350B0Span2_54_4_valid
    · exact cap_adv350B0Span2_55_3_valid
    · exact cap_adv350B0Span2_54_0_valid
    · exact cap_adv350B0Span2_54_3_valid
  have hExtra : model_adv350B0Span2_55.extra.eval (chartPoint p X)≤model_adv350B0Span2_55.extra.bound := by
    simp only [model_adv350B0Span2_55,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_55.signs i (model_adv350B0Span2_55.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_55 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_55,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_55 valid_adv350B0Span2_55

private def model_adv350B0Span2_56 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 54339343176200129643270874468554972605692082271142760603487465811648970014096350369041540871169796361983568944119327536215987431458330606333526917792340056 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_56_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4022406932227080887511740837153650130906547984238131611768030094335876634401852899166682988399862055669954429012049528163375460254209806967146512424609454451978255721222608373913205770310342351496841747023092779619438917226649304891031555397795874 (-463287635752423377/100000000000000000:ℚ) true)

private def tree_adv350B0Span2_56 : ChartTree 6 0 :=
  .leaf leaf_adv350B0Span2_56_0

private theorem support_adv350B0Span2_56 : ∀ j, ((model_adv350B0Span2_56.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_56_0_valid : leaf_adv350B0Span2_56_0.Valid model_adv350B0Span2_56 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_56) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_56_0 (by decide +kernel)

private theorem valid_adv350B0Span2_56 : tree_adv350B0Span2_56.Valid model_adv350B0Span2_56 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_56_0_valid

theorem middlePrimal_replay_adv350B0Span2_56 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_56.orders model_adv350B0Span2_56.signs := by
    simpa only [model_adv350B0Span2_56,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_56.orders model_adv350B0Span2_56.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_56.orders model_adv350B0Span2_56.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_56.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_56.extra.eval (chartPoint p X)≤model_adv350B0Span2_56.extra.bound := by
    simp only [model_adv350B0Span2_56,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_56.signs i (model_adv350B0Span2_56.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_56 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_56,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_56 valid_adv350B0Span2_56

private def model_adv350B0Span2_57 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 43939887506473931991850645524784149284844824030252064497188918318156191850812589739459207110708055122809323225122657758916201881131757162021600946477537368 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_57_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 4025397849263404537905791388400488814274706535998100945587618858808729710679405081162690618671940146391783646181269045452020664250446297034983444873619398754630587070220740274105596872119537165713502559941097885486283072981778892063326861417353250 (-463632112040723007/100000000000000000:ℚ) true)

private def tree_adv350B0Span2_57 : ChartTree 6 0 :=
  .leaf leaf_adv350B0Span2_57_0

private theorem support_adv350B0Span2_57 : ∀ j, ((model_adv350B0Span2_57.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_57_0_valid : leaf_adv350B0Span2_57_0.Valid model_adv350B0Span2_57 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_57) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_57_0 (by decide +kernel)

private theorem valid_adv350B0Span2_57 : tree_adv350B0Span2_57.Valid model_adv350B0Span2_57 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_57_0_valid

theorem middlePrimal_replay_adv350B0Span2_57 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_57.orders model_adv350B0Span2_57.signs := by
    simpa only [model_adv350B0Span2_57,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_57.orders model_adv350B0Span2_57.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_57.orders model_adv350B0Span2_57.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_57.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_57.extra.eval (chartPoint p X)≤model_adv350B0Span2_57.extra.bound := by
    simp only [model_adv350B0Span2_57,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_57.signs i (model_adv350B0Span2_57.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_57 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_57,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_57 valid_adv350B0Span2_57
private def model_adv350B0Span2_58 : ChartReplay 64 18 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 5706374772596507971928555669378129029880526526323909632172780005720233058954627416868577159700603409646592410017315435130862827486894521238439987806911512578351160780621314206579899915752357885832656857509244010170121691646575130173243623164759549019851436959445501658725852800190464718289253212792671743631157210722633589831218219327802405532240803813023581111376910677609086669665942690582493849693622928056535922419280334953467880661861229486842719413394961799256 j.val
  caps := ![cap_adv350B0Span2_54_0,cap_adv350B0Span2_54_1,cap_adv350B0Span2_55_0,cap_adv350B0Span2_55_1,cap_adv350B0Span2_54_4,cap_adv350B0Span2_54_3]
  extra := asRow 0 0

private def leaf_adv350B0Span2_58_0 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 4027306907004924460132252417706270121984970361018004112535372850340395330710166335208649724507472066182661517853990112505975607728360913275128420390568858904719639900551206839982731777115565059581004954361959532750597778894517241571618577951215744 (-289907496190985721/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_58_1 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3870910061062952868758399414545734113991217436687082460234521851676235293920207123541126642374673761182387622878294597904159568638399485586763331940225112001022227360947576173901113039345441373861363975060582871802733937513218933134279148348682370 (-1114596780180839913/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_58_2 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3690288605202574267248285100403777368162641083078019018124024014245920256790965794207410541588183680851628623083491612358714554270118257680335215932379605658393580876959115506938198990969427215215309338613053379345482048376284615822199184299733122 (-531294158288870931/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_58_3 : ReplayLeaf 18 6 := (decodeReplayLeaf 16 3833383491665029092350792895290655560460709802696875122634895187439589281018811317095578970343466133002832039027561195218671415891566430374178716541053982082506339483930776841319210920378409719666020848081990855162131607598435070124904221750685826 (-441516525820345803/100000000000000000:ℚ) true)

private def tree_adv350B0Span2_58 : ChartTree 18 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv350B0Span2_58_0)
        (.leaf leaf_adv350B0Span2_58_1))
      (.leaf leaf_adv350B0Span2_58_2))
    (.leaf leaf_adv350B0Span2_58_3)

private theorem support_adv350B0Span2_58 : ∀ j, ((model_adv350B0Span2_58.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_58_0_valid : leaf_adv350B0Span2_58_0.Valid model_adv350B0Span2_58 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_58) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350B0Span2_58_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_58_1_valid : leaf_adv350B0Span2_58_1.Valid model_adv350B0Span2_58 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_58) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350B0Span2_58_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_58_2_valid : leaf_adv350B0Span2_58_2.Valid model_adv350B0Span2_58 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_58) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350B0Span2_58_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_58_3_valid : leaf_adv350B0Span2_58_3.Valid model_adv350B0Span2_58 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_58) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B0Span2_58_3 (by decide +kernel)

private theorem valid_adv350B0Span2_58 : tree_adv350B0Span2_58.Valid model_adv350B0Span2_58 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B0Span2_58_0_valid,leaf_adv350B0Span2_58_1_valid⟩,leaf_adv350B0Span2_58_2_valid⟩,leaf_adv350B0Span2_58_3_valid⟩

theorem middlePrimal_replay_adv350B0Span2_58 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_58.orders model_adv350B0Span2_58.signs := by
    simpa only [model_adv350B0Span2_58,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_58.orders model_adv350B0Span2_58.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_58.orders model_adv350B0Span2_58.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_58.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_54_0_valid
    · exact cap_adv350B0Span2_54_1_valid
    · exact cap_adv350B0Span2_55_0_valid
    · exact cap_adv350B0Span2_55_1_valid
    · exact cap_adv350B0Span2_54_4_valid
    · exact cap_adv350B0Span2_54_3_valid
  have hExtra : model_adv350B0Span2_58.extra.eval (chartPoint p X)≤model_adv350B0Span2_58.extra.bound := by
    simp only [model_adv350B0Span2_58,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_58.signs i (model_adv350B0Span2_58.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_58 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_58,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_58 valid_adv350B0Span2_58
private def model_adv350B0Span2_59 : ChartReplay 64 26 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 7180033341279407827172349015125034191060826707239123345201309272886922412577988003271839806108994480748691632857523243784109931689099302218013868630020980641240450059611183653220759196496949102432608415499315536375591516789125348608232295300591100917618184101773222928601816330243639848291228967405622725490886432542537575912846231248478849365799508068011684706007239380220532640541618214960032351437234777662611233565991931121255874801204836985529428906859612068507735973157213613938236328644974479197996478256743975514631448191691745816975399299142226888644940279364447316338655644394959719937810823789547768270200269716534681371758381535523051979797875015449993737584611 j.val
  caps := ![cap_adv350B0Span2_55_0,cap_adv350B0Span2_55_1,cap_adv350B0Span2_54_4,cap_adv350B0Span2_54_0,cap_adv350B0Span2_55_3,cap_adv350B0Span2_54_1,cap_adv350B0Span2_54_3,cap_adv350B0Span2_54_2]
  extra := asRow 0 0

private def leaf_adv350B0Span2_59_0 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 4025995391916156999955811538592190977655220828940544192372628371181225411263740032895356590699097203477665540579782841672082123220290764440954543566316980686932548411700755450935338369263712290389447795625096855421289861261074067314752086264533120 (-289813085816536173/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_59_1 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3646481860179995581287463648360874353628396604686508185457848836853203854307567926526951534268904283782339441783046041004894002625238829508191815133364085650661643112133291113051720598768862115407994981565095505653208125758873424901474798703603840 (-209994903463460679/50000000000000000:ℚ) true)
private def leaf_adv350B0Span2_59_2 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3382013743349614124881434547412191700423273886743553062243830181296243217762227044164411382129892698369072459533222667259679156447318093194531943575261968092271063400581625286444126040665546785650716981201631312578514396011667249902666979112657026 (-973823102266712241/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_59_3 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3712531095736945707230658306046646556218825398177975704888461103077567627781615846007183687134650073082734319066676370535489850481284459264441366537185321366175311879005169731612406547850376107176617316802167412272947335906807497023197923138195584 (-1068992867356770417/250000000000000000:ℚ) true)
private def leaf_adv350B0Span2_59_4 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3889384420175599980292633540879476982642764067527309443592671815674445867221576967217932271903869131674511738094104844164796696008796646517528527798137254942942801553379857105400376370086982841256917260075951975817802387702760030708632624368963712 (-2239832691252330306513/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_59_5 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 3866239169046583089385371387166740523786405161822094492463305911332470070924773953467385899979109564374058258830002896161304080938023822156807972205781355293749426567023102954666068013355984345498238698734819466316062829828884237626415040454959234 (-556625924596752663/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_59_6 : ReplayLeaf 26 8 := (decodeReplayLeaf 16 4004291291453377992873302255647177396685268725751906453236581859525672915464990680423323576124989433450034114582535510031430486721569132119306760139467065973083911821873742217111188713452128445247339549958854821335383743699993517386505040840536194 (-2306005650917934363/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_59 : ChartTree 26 8 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B0Span2_59_0)
              (.leaf leaf_adv350B0Span2_59_1))
            (.leaf leaf_adv350B0Span2_59_2))
          (.leaf leaf_adv350B0Span2_59_3))
        (.leaf leaf_adv350B0Span2_59_4))
      (.leaf leaf_adv350B0Span2_59_5))
    (.leaf leaf_adv350B0Span2_59_6)

private theorem support_adv350B0Span2_59 : ∀ j, ((model_adv350B0Span2_59.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_59_0_valid : leaf_adv350B0Span2_59_0.Valid model_adv350B0Span2_59 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv350B0Span2_59_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_59_1_valid : leaf_adv350B0Span2_59_1.Valid model_adv350B0Span2_59 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B0Span2_59_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_59_2_valid : leaf_adv350B0Span2_59_2.Valid model_adv350B0Span2_59 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B0Span2_59_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_59_3_valid : leaf_adv350B0Span2_59_3.Valid model_adv350B0Span2_59 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B0Span2_59_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_59_4_valid : leaf_adv350B0Span2_59_4.Valid model_adv350B0Span2_59 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B0Span2_59_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_59_5_valid : leaf_adv350B0Span2_59_5.Valid model_adv350B0Span2_59 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv350B0Span2_59_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_59_6_valid : leaf_adv350B0Span2_59_6.Valid model_adv350B0Span2_59 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_59) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_59_6 (by decide +kernel)

private theorem valid_adv350B0Span2_59 : tree_adv350B0Span2_59.Valid model_adv350B0Span2_59 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_59_0_valid,leaf_adv350B0Span2_59_1_valid⟩,leaf_adv350B0Span2_59_2_valid⟩,leaf_adv350B0Span2_59_3_valid⟩,leaf_adv350B0Span2_59_4_valid⟩,leaf_adv350B0Span2_59_5_valid⟩,leaf_adv350B0Span2_59_6_valid⟩

theorem middlePrimal_replay_adv350B0Span2_59 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_59.orders model_adv350B0Span2_59.signs := by
    simpa only [model_adv350B0Span2_59,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_59.orders model_adv350B0Span2_59.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_59.orders model_adv350B0Span2_59.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_59.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_55_0_valid
    · exact cap_adv350B0Span2_55_1_valid
    · exact cap_adv350B0Span2_54_4_valid
    · exact cap_adv350B0Span2_54_0_valid
    · exact cap_adv350B0Span2_55_3_valid
    · exact cap_adv350B0Span2_54_1_valid
    · exact cap_adv350B0Span2_54_3_valid
    · exact cap_adv350B0Span2_54_2_valid
  have hExtra : model_adv350B0Span2_59.extra.eval (chartPoint p X)≤model_adv350B0Span2_59.extra.bound := by
    simp only [model_adv350B0Span2_59,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_59.signs i (model_adv350B0Span2_59.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_59 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_59,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_59 valid_adv350B0Span2_59

private def model_adv350B0Span2_60 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 250918748295702604685724128766497243234924929260175373934354928042087935055960 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350B0Span2_60_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 4009864136609520723317772343728575391515717515295532506159778465879868925424461714384459949261591223456477684821311485022970787719653993355500338541801925875989191965857772979750684068309868405739613991454803338319079556248399414970733068219842594 (-2309214964554652737/500000000000000000:ℚ) true)

private def tree_adv350B0Span2_60 : ChartTree 3 0 :=
  .leaf leaf_adv350B0Span2_60_0

private theorem support_adv350B0Span2_60 : ∀ j, ((model_adv350B0Span2_60.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_60_0_valid : leaf_adv350B0Span2_60_0.Valid model_adv350B0Span2_60 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_60) (R:=tailRatioRanges (1:ℚ)) leaf_adv350B0Span2_60_0 (by decide +kernel)

private theorem valid_adv350B0Span2_60 : tree_adv350B0Span2_60.Valid model_adv350B0Span2_60 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350B0Span2_60_0_valid

theorem middlePrimal_replay_adv350B0Span2_60 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_60.orders model_adv350B0Span2_60.signs := by
    simpa only [model_adv350B0Span2_60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_60.orders model_adv350B0Span2_60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_60.orders model_adv350B0Span2_60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_60.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350B0Span2_60.extra.eval (chartPoint p X)≤model_adv350B0Span2_60.extra.bound := by
    simp only [model_adv350B0Span2_60,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_60.signs i (model_adv350B0Span2_60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_60 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_60 valid_adv350B0Span2_60
private def model_adv350B0Span2_61 : ChartReplay 64 10 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 1666994938497272224606175506780058100604335341728648533631113321077464881020820929445622268271006000707307829335048182063288929919282425574435195378480502030039334378773806588761371874513375833411332351215934079260566333162707680901587414892450129991176493144 j.val
  caps := ![cap_adv350B0Span2_54_0,cap_adv350B0Span2_54_2,cap_adv350B0Span2_54_4]
  extra := asRow 0 0

private def leaf_adv350B0Span2_61_0 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 4001367054561383480374664976199266674257733447674291509345181138979473418366178036732162327336194381323359547449396344065881230000254143944616623819084501484205909850270936361408313541327067944484529287395770429969020939090874432100462921625055360 (-18002512773283017/3906250000000000:ℚ) true)
private def leaf_adv350B0Span2_61_1 : ReplayLeaf 10 3 := (decodeReplayLeaf 16 3532100433648914025179137618468205473226512323160179507653510146034823908854687167549794082697438149419661014271114233871096053356211164859905448427289488960767391111158876426161744544927065261264887885726260094250361674140041561548234642036068480 (-231083258749071/50000000000000:ℚ) true)

private def tree_adv350B0Span2_61 : ChartTree 10 3 :=
  .split 2 true
    (.leaf leaf_adv350B0Span2_61_0)
    (.leaf leaf_adv350B0Span2_61_1)

private theorem support_adv350B0Span2_61 : ∀ j, ((model_adv350B0Span2_61.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem leaf_adv350B0Span2_61_0_valid : leaf_adv350B0Span2_61_0.Valid model_adv350B0Span2_61 ((tailRatioRanges (1:ℚ)).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_61) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true false) leaf_adv350B0Span2_61_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_61_1_valid : leaf_adv350B0Span2_61_1.Valid model_adv350B0Span2_61 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_61) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B0Span2_61_1 (by decide +kernel)

private theorem valid_adv350B0Span2_61 : tree_adv350B0Span2_61.Valid model_adv350B0Span2_61 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B0Span2_61_0_valid,leaf_adv350B0Span2_61_1_valid⟩

theorem middlePrimal_replay_adv350B0Span2_61 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_61.orders model_adv350B0Span2_61.signs := by
    simpa only [model_adv350B0Span2_61,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_61.orders model_adv350B0Span2_61.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_61.orders model_adv350B0Span2_61.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_61.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_54_0_valid
    · exact cap_adv350B0Span2_54_2_valid
    · exact cap_adv350B0Span2_54_4_valid
  have hExtra : model_adv350B0Span2_61.extra.eval (chartPoint p X)≤model_adv350B0Span2_61.extra.bound := by
    simp only [model_adv350B0Span2_61,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_61.signs i (model_adv350B0Span2_61.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_61 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_61,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_61 valid_adv350B0Span2_61
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_53 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_54 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_55 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_56 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_57 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_58 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_59 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_60 p ha hb X h
  · exact middlePrimal_replay_adv350B0Span2_61 p ha hb X h

#print axioms solution
