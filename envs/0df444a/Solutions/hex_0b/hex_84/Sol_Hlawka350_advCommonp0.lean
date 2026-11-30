-- Prove2me | solution 1 for Hlawka350.advCommonp0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:22:33.95892+00:00
-- url     : https://prove2.me/submissions/c0eeb42c-808b-4456-9d12-f6dc347a9225

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private def model_adv350Common_0 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 41701107854526010422627735 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_0_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 7 2916424896888816438818196319596193358728914725686006429541593576270283750125306528301180051986637447012352 (-2289148928584490067/500000000000000000:ℚ) true)

private def tree_adv350Common_0 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_0_0

private theorem support_adv350Common_0 : ∀ j, ((model_adv350Common_0.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_0_0_valid : leaf_adv350Common_0_0.Valid model_adv350Common_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_0_0 (by decide +kernel)

private theorem valid_adv350Common_0 : tree_adv350Common_0.Valid model_adv350Common_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_0_0_valid

theorem middlePrimal_replay_adv350Common_0 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_0.orders model_adv350Common_0.signs := by
    simpa only [model_adv350Common_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_0.orders model_adv350Common_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_0.orders model_adv350Common_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_0.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_0.extra.eval (chartPoint p X)≤model_adv350Common_0.extra.bound := by
    simp only [model_adv350Common_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_0.signs i (model_adv350Common_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_0 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_0 valid_adv350Common_0

private def model_adv350Common_1 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 41701107854526010422627735 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_1_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 9 59152124336986563210956300630514058456948135187997454107175456872335819680679808497508172823504036700419502706385614174065949064651382784 (-457829786842108923/100000000000000000:ℚ) true)

private def tree_adv350Common_1 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_1_0

private theorem support_adv350Common_1 : ∀ j, ((model_adv350Common_1.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_1_0_valid : leaf_adv350Common_1_0.Valid model_adv350Common_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_1_0 (by decide +kernel)

private theorem valid_adv350Common_1 : tree_adv350Common_1.Valid model_adv350Common_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_1_0_valid

theorem middlePrimal_replay_adv350Common_1 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_1.orders model_adv350Common_1.signs := by
    simpa only [model_adv350Common_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_1.orders model_adv350Common_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_1.orders model_adv350Common_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_1.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_1.extra.eval (chartPoint p X)≤model_adv350Common_1.extra.bound := by
    simp only [model_adv350Common_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_1.signs i (model_adv350Common_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_1 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_1 valid_adv350Common_1

private def model_adv350Common_2 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 227184388307964598200973648619358215694864794486265287389302357858686268532379 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 879797293917203757925505368032529322952759372564467672479068559541098073602429862996661720949687525007318208376453797181898617866228001342568855349550829332947369009152 (-1143353408627604890157/250000000000000000000:ℚ) true)

private def tree_adv350Common_2 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_2_0

private theorem support_adv350Common_2 : ∀ j, ((model_adv350Common_2.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_2_0_valid : leaf_adv350Common_2_0.Valid model_adv350Common_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_2_0 (by decide +kernel)

private theorem valid_adv350Common_2 : tree_adv350Common_2.Valid model_adv350Common_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_2_0_valid

theorem middlePrimal_replay_adv350Common_2 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_2.orders model_adv350Common_2.signs := by
    simpa only [model_adv350Common_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_2.orders model_adv350Common_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_2.orders model_adv350Common_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_2.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_2.extra.eval (chartPoint p X)≤model_adv350Common_2.extra.bound := by
    simp only [model_adv350Common_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_2.signs i (model_adv350Common_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_2 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_2 valid_adv350Common_2

private def model_adv350Common_3 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 290997986989017439273403213922786460823974835675761109275425441077387865285554 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_3_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 158192300630564091807083523012060243527337355520414471533896423723282145105990824285397422942860604397958242320144776304135813931958891155875165847021586733377257820160 (-89709523256461991547/20000000000000000000:ℚ) true)

private def tree_adv350Common_3 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_3_0

private theorem support_adv350Common_3 : ∀ j, ((model_adv350Common_3.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_3_0_valid : leaf_adv350Common_3_0.Valid model_adv350Common_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_3_0 (by decide +kernel)

private theorem valid_adv350Common_3 : tree_adv350Common_3.Valid model_adv350Common_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_3_0_valid

theorem middlePrimal_replay_adv350Common_3 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_3.orders model_adv350Common_3.signs := by
    simpa only [model_adv350Common_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_3.orders model_adv350Common_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_3.orders model_adv350Common_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_3.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_3.extra.eval (chartPoint p X)≤model_adv350Common_3.extra.bound := by
    simp only [model_adv350Common_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_3.signs i (model_adv350Common_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_3 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_3 valid_adv350Common_3

private def model_adv350Common_4 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 17730841149991944481429155253757012629980726760143682926577255576442819037340117115516333242830928755527 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_4_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 11 438074353238273420393441409499270953133906980896226026600724660821755551502575880167029354312446306034144417638828041368748694081586110658635564562580993693577480753152 (-2311864566612310862991/500000000000000000000:ℚ) true)

private def tree_adv350Common_4 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_4_0

private theorem support_adv350Common_4 : ∀ j, ((model_adv350Common_4.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_4_0_valid : leaf_adv350Common_4_0.Valid model_adv350Common_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_4_0 (by decide +kernel)

private theorem valid_adv350Common_4 : tree_adv350Common_4.Valid model_adv350Common_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_4_0_valid

theorem middlePrimal_replay_adv350Common_4 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_4.orders model_adv350Common_4.signs := by
    simpa only [model_adv350Common_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_4.orders model_adv350Common_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_4.orders model_adv350Common_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_4.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_4.extra.eval (chartPoint p X)≤model_adv350Common_4.extra.bound := by
    simp only [model_adv350Common_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_4.signs i (model_adv350Common_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_4 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_4 valid_adv350Common_4

private def model_adv350Common_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 191123027694249515232073511333359769606240830723974187731311545068714033306991 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 3711445915909167350890045440273834903755993701764026925909826365722629032646709325650764020464802960330497699508950728537320866520495345497540610743989146336560747393024 (-1156351908938048162169/250000000000000000000:ℚ) true)

private def tree_adv350Common_5 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_5_0

private theorem support_adv350Common_5 : ∀ j, ((model_adv350Common_5.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_5_0_valid : leaf_adv350Common_5_0.Valid model_adv350Common_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_5_0 (by decide +kernel)

private theorem valid_adv350Common_5 : tree_adv350Common_5.Valid model_adv350Common_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_5_0_valid

theorem middlePrimal_replay_adv350Common_5 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_5.orders model_adv350Common_5.signs := by
    simpa only [model_adv350Common_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_5.orders model_adv350Common_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_5.orders model_adv350Common_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_5.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_5.extra.eval (chartPoint p X)≤model_adv350Common_5.extra.bound := by
    simp only [model_adv350Common_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_5.signs i (model_adv350Common_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_5 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_5 valid_adv350Common_5

private def model_adv350Common_6 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 31781676444029959320516558 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_6_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 16725233964443867722932466371844264640826887157631416610910069214001506248561096371076527934595693986250448921290701568173705677400841304008625707668924942360794005854686394803448819712 (-545057102582873792007/125000000000000000000:ℚ) true)

private def tree_adv350Common_6 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_6_0

private theorem support_adv350Common_6 : ∀ j, ((model_adv350Common_6.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_6_0_valid : leaf_adv350Common_6_0.Valid model_adv350Common_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_6_0 (by decide +kernel)

private theorem valid_adv350Common_6 : tree_adv350Common_6.Valid model_adv350Common_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_6_0_valid

theorem middlePrimal_replay_adv350Common_6 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_6.orders model_adv350Common_6.signs := by
    simpa only [model_adv350Common_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_6.orders model_adv350Common_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_6.orders model_adv350Common_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_6.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_6.extra.eval (chartPoint p X)≤model_adv350Common_6.extra.bound := by
    simp only [model_adv350Common_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_6.signs i (model_adv350Common_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_6 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_6 valid_adv350Common_6

private def model_adv350Common_7 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 33703596594777629718668954 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_7_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 13328380027094701511245279145974152906010649059053623378706489918366023443944713589475580077220918368589757681079126129758816796470393778848037129240727752981969218326638439599341228032 (-1123119559046027256843/250000000000000000000:ℚ) true)

private def tree_adv350Common_7 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_7_0

private theorem support_adv350Common_7 : ∀ j, ((model_adv350Common_7.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_7_0_valid : leaf_adv350Common_7_0.Valid model_adv350Common_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_7_0 (by decide +kernel)

private theorem valid_adv350Common_7 : tree_adv350Common_7.Valid model_adv350Common_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_7_0_valid

theorem middlePrimal_replay_adv350Common_7 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_7.orders model_adv350Common_7.signs := by
    simpa only [model_adv350Common_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_7.orders model_adv350Common_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_7.orders model_adv350Common_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_7.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_7.extra.eval (chartPoint p X)≤model_adv350Common_7.extra.bound := by
    simp only [model_adv350Common_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_7.signs i (model_adv350Common_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_7 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_7 valid_adv350Common_7

private def model_adv350Common_8 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 41701107854526010422627734 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_8_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 10 266397485122225933839230891556289444043370753796727838470792118664008306684853400668501673383595394807995159893663795504461562962191358314659966718877696 (-2289148914508192467/500000000000000000:ℚ) true)

private def tree_adv350Common_8 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_8_0

private theorem support_adv350Common_8 : ∀ j, ((model_adv350Common_8.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_8_0_valid : leaf_adv350Common_8_0.Valid model_adv350Common_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_8_0 (by decide +kernel)

private theorem valid_adv350Common_8 : tree_adv350Common_8.Valid model_adv350Common_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_8_0_valid

theorem middlePrimal_replay_adv350Common_8 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_8.orders model_adv350Common_8.signs := by
    simpa only [model_adv350Common_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_8.orders model_adv350Common_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_8.orders model_adv350Common_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_8.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_8.extra.eval (chartPoint p X)≤model_adv350Common_8.extra.bound := by
    simp only [model_adv350Common_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_8.signs i (model_adv350Common_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_8 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_8 valid_adv350Common_8
private def cap_adv350Common_9_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_0_valid : cap_adv350Common_9_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_9_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_1_valid : cap_adv350Common_9_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_9_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_2_valid : cap_adv350Common_9_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_9_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_3_valid : cap_adv350Common_9_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_9_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_4_valid : cap_adv350Common_9_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_9_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_5_valid : cap_adv350Common_9_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_9_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_9_6_valid : cap_adv350Common_9_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_9_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_9 : ChartReplay 64 63 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 35721667314307834676644480764386813088094193597679625963869207112675914816258898562030770639636736360375426072310849456409077923347713372466664617742900521693682964560809033741504736233915995481444076027177966872245353705283328680881559985576031782568433646477123675707677350823453286909226703730275311194594940029937178408021760836302433797404569310451755286685369749095845957001037582055333200235612804061146832889182058740156445417152399656031067125310239985785680424548458243903309468341929893420298587898446428085784246738551989445517820474024379393704341151842529671915683845178384857851488788751382704101938231999099533824914530436884126071729496236228267262872549434945920665146589383792213601532940387494804074423585590086050542782516978769683985485838498670554624711456365194008999118122011286315808859920038374624463806262347846037854079612431644291558556400477428749765794961406669626959598138898859047383748311225264275476771481638226899381128949971375179190232019819019917665726819038822968279050994689234818174113729330782368056161853617944506418295166240834990776039884946993427421599878697170710941784196645822346151686232134759380948556179351908698941641346064074064348911375606805140175757252055842265028958132375615887094631295588388377586941819482233883568548654587507847172290586774563484497113198222819208384581435232559552518435857890175565465839581063273726952501514076513602620472245049664065514746923922032436134870100747707555692941771506815947633535245596826988788594778173861636819271022151379982384105985068763793872908700863229298405619080749029698425071480429803661200588210647610827791001653036795 j.val
  caps := ![cap_adv350Common_9_0,cap_adv350Common_9_1,cap_adv350Common_9_2,cap_adv350Common_9_3,cap_adv350Common_9_4,cap_adv350Common_9_5,cap_adv350Common_9_6]
  extra := asRow 0 0

private def leaf_adv350Common_9_0 : ReplayLeaf 63 7 := (decodeReplayLeaf 12 5050507391814803027603533340765839337200167530892036411594133648912136943653186326233450260927259055082392413951076716795049042702024027577984978062181493874301516269242766086580044032 (-1116893735871662506563/250000000000000000000:ℚ) true)
private def leaf_adv350Common_9_1 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 540033555540057328709624779938414692525621022186751454948709065537023750224344325163147382728723901061757800710118216761201937257506831976440501655307332112284905020245958419919955160455435736745967357235111213869922770900317019011518173993369729 (-2220466060070361653403/500000000000000000000:ℚ) true)
private def leaf_adv350Common_9_2 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 723347899447926501331763322909622641588595452342675791238051679597486788700837086133640224448200427967778513472371180717316823578897823764628989166087968791156993651639283622689861130640166620283970106893710279456240912728277194523224136034636034 (-285847014687346445967/62500000000000000000:ℚ) true)
private def leaf_adv350Common_9_3 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 515412589466863497072815315490600065111870062250704299602484372569010549486798646882890327534643710140862277552603440489445791006503097342899351370971348715765427773902813917384435225496910551446887915341948920755544381245173795859800425111888130 (-289716497498450233791/62500000000000000000:ℚ) true)
private def leaf_adv350Common_9_4 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 2991860899694096765912879680035948725191739954114287599908205062737006757328590930869301868541256620164205307383421864402198881110793189491446576663752304851665115762037879770639821296104497971130427342093998710950407172536541136574898914565652736 (-570297319118521077/125000000000000000:ℚ) true)
private def leaf_adv350Common_9_5 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 1405981475082598521696109328935482342345380676134231340740572889398012024227761082474213973232090427261244026563269938266220306733352993435279615150494587039924805370393887324299903411005070710252862189067648279144782607056050068223651334235381888 (-1112643617771325206763/250000000000000000000:ℚ) true)
private def leaf_adv350Common_9_6 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 1795276567240892915924143638053401749012175990941379709475644256472792661575289616791325395376659276210338211345029016601580667748074499245709208203815121483445143370717122893841962059717964284643003022912912254926792002596081786528225663758774402 (-554690822711067702411/125000000000000000000:ℚ) true)
private def leaf_adv350Common_9_7 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 701735432089736818120963751908174884527360516250479438072173825394810436782467086897488626429855570998995282021854484873193166030114855108273203141114492418117978777973108091684164554907483271228816598083163023416688078374071977798743618943553664 (-1158193392813848691981/250000000000000000000:ℚ) true)
private def leaf_adv350Common_9_8 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 575069934110476500031953783701143696188909531025144548853509786821970028267585699462449368462837458123594380461511494952052525621784776381427074959858295848498538261028989905183777759112393592979437252656891554398460152879843841738228633357615363 (-1158955661764447759131/250000000000000000000:ℚ) true)
private def leaf_adv350Common_9_9 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 2990809332980486505100538832556412233979537374619591099435940963271606512835077597580491828021674288659976433384163521895544233870156898414280839694675158237440017570840558316420648811892450459083328075924222305332836748297541919544123829255241988 (-2281012748818706889/500000000000000000:ℚ) true)
private def leaf_adv350Common_9_10 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 1674478974056430282163287974610993365579923976165176254338113822561630684416124926840537764494147685883556655149834404832100063431311785306156853930450740007671398218966514854312837259737904207308978199034780001930075024393680742462178219158241540 (-444050811439893417/100000000000000000:ℚ) true)
private def leaf_adv350Common_9_11 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 1844362009423557322836986726556184739689410816375720888223645148692021410321214396773130393650121854624335562245891890713329406206018832524115994892029892294708610939643259805898705286220421026955180269980571596418820200576480069501517346797375748 (-2218145348299557384393/500000000000000000000:ℚ) true)
private def leaf_adv350Common_9_12 : ReplayLeaf 63 7 := (decodeReplayLeaf 15 169233173800064445437319452765034829453752672376385339704818659281362374864267660014996317261110440075624193179326532077960653999393410478478211403101924424136564345565857111475771027541528924402662461675215567558312559834240180484 (-1158983500227134011263/250000000000000000000:ℚ) true)
private def leaf_adv350Common_9_13 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 1433303898643706067733551781330966514407942452221362002774336139537008939371999768611195882530586442950178006444891097046321995458831351902967808607843467267793661708110677420076191978808912163904931672495788876169626912875244148473209134629019778 (-2309232726680281298391/500000000000000000000:ℚ) true)
private def leaf_adv350Common_9_14 : ReplayLeaf 63 7 := (decodeReplayLeaf 16 1775321518220176148417114223006176846000730164219091573552437681186514542196490928456346014413505646409146762889887293055807596750788524542265606564979217201315847954036824292708061873866185414508234363648980711362733750664885787064038910197858564 (-579503675063720766117/125000000000000000000:ℚ) true)

private def tree_adv350Common_9 : ChartTree 63 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_9_0)
          (.leaf leaf_adv350Common_9_1))
        (.leaf leaf_adv350Common_9_2))
      (.split 1 true
        (.leaf leaf_adv350Common_9_3)
        (.split 2 false
          (.split 0 true
            (.split 2 true
              (.leaf leaf_adv350Common_9_4)
              (.leaf leaf_adv350Common_9_5))
            (.leaf leaf_adv350Common_9_6))
          (.leaf leaf_adv350Common_9_7))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv350Common_9_8)
        (.split 2 false
          (.split 1 true
            (.split 2 true
              (.leaf leaf_adv350Common_9_9)
              (.leaf leaf_adv350Common_9_10))
            (.leaf leaf_adv350Common_9_11))
          (.leaf leaf_adv350Common_9_12)))
      (.split 0 true
        (.leaf leaf_adv350Common_9_13)
        (.leaf leaf_adv350Common_9_14)))

private theorem support_adv350Common_9 : ∀ j, ((model_adv350Common_9.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_9_0_valid : leaf_adv350Common_9_0.Valid model_adv350Common_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_9_0 (by decide +kernel)
private theorem leaf_adv350Common_9_1_valid : leaf_adv350Common_9_1.Valid model_adv350Common_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_9_1 (by decide +kernel)
private theorem leaf_adv350Common_9_2_valid : leaf_adv350Common_9_2.Valid model_adv350Common_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_9_2 (by decide +kernel)
private theorem leaf_adv350Common_9_3_valid : leaf_adv350Common_9_3.Valid model_adv350Common_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_9_3 (by decide +kernel)
private theorem leaf_adv350Common_9_4_valid : leaf_adv350Common_9_4.Valid model_adv350Common_9 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv350Common_9_4 (by decide +kernel)
private theorem leaf_adv350Common_9_5_valid : leaf_adv350Common_9_5.Valid model_adv350Common_9 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv350Common_9_5 (by decide +kernel)
private theorem leaf_adv350Common_9_6_valid : leaf_adv350Common_9_6.Valid model_adv350Common_9 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_adv350Common_9_6 (by decide +kernel)
private theorem leaf_adv350Common_9_7_valid : leaf_adv350Common_9_7.Valid model_adv350Common_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_adv350Common_9_7 (by decide +kernel)
private theorem leaf_adv350Common_9_8_valid : leaf_adv350Common_9_8.Valid model_adv350Common_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_9_8 (by decide +kernel)
private theorem leaf_adv350Common_9_9_valid : leaf_adv350Common_9_9.Valid model_adv350Common_9 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350Common_9_9 (by decide +kernel)
private theorem leaf_adv350Common_9_10_valid : leaf_adv350Common_9_10.Valid model_adv350Common_9 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350Common_9_10 (by decide +kernel)
private theorem leaf_adv350Common_9_11_valid : leaf_adv350Common_9_11.Valid model_adv350Common_9 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv350Common_9_11 (by decide +kernel)
private theorem leaf_adv350Common_9_12_valid : leaf_adv350Common_9_12.Valid model_adv350Common_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_adv350Common_9_12 (by decide +kernel)
private theorem leaf_adv350Common_9_13_valid : leaf_adv350Common_9_13.Valid model_adv350Common_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_9_13 (by decide +kernel)
private theorem leaf_adv350Common_9_14_valid : leaf_adv350Common_9_14.Valid model_adv350Common_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_9_14 (by decide +kernel)

private theorem valid_adv350Common_9 : tree_adv350Common_9.Valid model_adv350Common_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_9_0_valid,leaf_adv350Common_9_1_valid⟩,leaf_adv350Common_9_2_valid⟩,⟨leaf_adv350Common_9_3_valid,⟨⟨⟨leaf_adv350Common_9_4_valid,leaf_adv350Common_9_5_valid⟩,leaf_adv350Common_9_6_valid⟩,leaf_adv350Common_9_7_valid⟩⟩⟩,⟨⟨leaf_adv350Common_9_8_valid,⟨⟨⟨leaf_adv350Common_9_9_valid,leaf_adv350Common_9_10_valid⟩,leaf_adv350Common_9_11_valid⟩,leaf_adv350Common_9_12_valid⟩⟩,⟨leaf_adv350Common_9_13_valid,leaf_adv350Common_9_14_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_9 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_9.orders model_adv350Common_9.signs := by
    simpa only [model_adv350Common_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_9.orders model_adv350Common_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_9.orders model_adv350Common_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_9.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_9_0_valid
    · exact cap_adv350Common_9_1_valid
    · exact cap_adv350Common_9_2_valid
    · exact cap_adv350Common_9_3_valid
    · exact cap_adv350Common_9_4_valid
    · exact cap_adv350Common_9_5_valid
    · exact cap_adv350Common_9_6_valid
  have hExtra : model_adv350Common_9.extra.eval (chartPoint p X)≤model_adv350Common_9.extra.bound := by
    simp only [model_adv350Common_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_9.signs i (model_adv350Common_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_9 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_9 valid_adv350Common_9
private def cap_adv350Common_10_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_10_3_valid : cap_adv350Common_10_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_10_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_10 : ChartReplay 64 46 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 372830374607763024179814177822366791198738412835862131092108648983172339349475701640216983764736009719995408157831737910605079842596927820737203454755175349561959811394460080041333376258017271126785404715513691036718278617773932251593549146599471019160827337738310146938806334769648106171379750931726908526926415675882336036337915422842300644326259485401214138871251366574054409533297254739708603063238003677527499415147386700199930711466175324205318508633038184681900713761451821937309037467257064924142562040855366371928878137117741781462651908705008358675867656147275566893410657322560801626056362536883741744748292295300048238825681839180215770753920365802251237732030282733168451727735253917477376700709205065171099293130115509261100185481361446932788546167126915039744526478974224312557591713367846199891143215533900857133761156647065514087831753597627437254206969307575476667672464690366128004909311427118872832967977616405334241842522472466572216004268828258912633714309403143873706041673808361431037962864769879005446205132045357703495123231001915225463414047347785675947380454416860452813378017244300037958288187918868013973598464602007381880331340520934229358080243492456329775799 j.val
  caps := ![cap_adv350Common_9_0,cap_adv350Common_9_3,cap_adv350Common_9_1,cap_adv350Common_10_3,cap_adv350Common_9_2,cap_adv350Common_9_4,cap_adv350Common_9_6,cap_adv350Common_9_5]
  extra := asRow 0 0

private def leaf_adv350Common_10_0 : ReplayLeaf 46 8 := (decodeReplayLeaf 12 7836614320439627603067497708552883268768107406483009307504800421189400310551605313528113947108994664090386396172617355299998552905622328788862025332671459356775796236277079194133954816 (-2252193213221336521077/500000000000000000000:ℚ) true)
private def leaf_adv350Common_10_1 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 298519870019413355039719743639519057608231702667154539599922824851706744827492915592598535505920205204328930112482042683760890537853716848784493179191344089534056799592446801645889182267902948788232595446330229368531350574379912455372390759788800 (-2275889699013025453503/500000000000000000000:ℚ) true)
private def leaf_adv350Common_10_2 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 803528272497894333130352401045159530596218430604055873691942837572840331069461384859586913055632309501567406301973505443264223284641896086411242760848862467271146225350201118686573477499000297500711875562751954470641198272387196198925614561984641 (-1144338254991269639163/250000000000000000000:ℚ) true)
private def leaf_adv350Common_10_3 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 425728889315747470984785868434041488811565100474836754647635228488190707472632184537583866987506726649090971344938282920909309358982689305742247978123458746875450138607690621710097543656210891440324735380761558733466464336513826837240219220037892 (-1143742703615778085089/250000000000000000000:ℚ) true)
private def leaf_adv350Common_10_4 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 3002447596812068127745398187008840556127408719604694031629292680776485954656802928543886782302892674030823217815871042771154776034771549794734441053770795704025865939514504130304350772538169708468756589838396338173150283600329377377836396956451072 (-28769287007307626499/6250000000000000000:ℚ) true)
private def leaf_adv350Common_10_5 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 344506144118945810856818552762568013120099218153158064885577665854799280717080677148929952357477054253143296533222694957129690742217410964102738824543975364811833764467980506192881214591869613044214671253116584956075923012994245017739174266196098 (-2220754407560897465901/500000000000000000000:ℚ) true)
private def leaf_adv350Common_10_6 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 849462296453081782778489298678737477370738503852315756778651689470665958151960577930148962543560169407469276624727497994841240771454268976429598912171307761697903164808280347346626487781197728219919522197112812226640579934607064252302144069271809 (-578981156083986165183/125000000000000000000:ℚ) true)
private def leaf_adv350Common_10_7 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 2689281902654179272138000230593965790099520238147100548529392881502019394162849938072860853608565844173836616800334810934354501852193416416428657279565762468414053227033821124657343249018870520253824298856151846033253348848806559412257557573411077 (-229945343593115507793/50000000000000000000:ℚ) true)
private def leaf_adv350Common_10_8 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 372708380928154296161108049050755391499406156216376568429278574946014183668466114804981701714064773106898551698008245733195567196411941006704648262689894374596801155474558959820456100583634546558953144334641833699466945552139448181938512517021957 (-1110391476913925520843/250000000000000000000:ℚ) true)
private def leaf_adv350Common_10_9 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 660595476089408259632239923337106726433733803147016204378132035276090788777851705650299431879548058779648210174683960008625351409216819622911571768230414193747978028788326710059292267487070482545178873601036315333315732606357652725254785005093121 (-1148020604486473494063/250000000000000000000:ℚ) true)
private def leaf_adv350Common_10_10 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 697544506877877624607022589760913747412462828508541166017564376377773790906387279565216146579568231874290160685813152483733714594046734411131033245341707550155197654861301037202070255119921654259584397417510761618602727262265219644857108515172613 (-451814209971517304589/100000000000000000000:ℚ) true)
private def leaf_adv350Common_10_11 : ReplayLeaf 46 8 := (decodeReplayLeaf 13 19597743894809798266377904794221318727984509100961857495896870326466068410201518435630175622725658829435722792886106310683621906234588224686277705171250378789912696395347527932524191355059189897261317 (-2231337563223646588191/500000000000000000000:ℚ) true)

private def tree_adv350Common_10 : ChartTree 46 8 :=
  .split 0 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_10_0)
          (.leaf leaf_adv350Common_10_1))
        (.leaf leaf_adv350Common_10_2))
      (.split 1 false
        (.leaf leaf_adv350Common_10_3)
        (.split 0 true
          (.leaf leaf_adv350Common_10_4)
          (.leaf leaf_adv350Common_10_5))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv350Common_10_6)
        (.split 1 true
          (.leaf leaf_adv350Common_10_7)
          (.leaf leaf_adv350Common_10_8)))
      (.split 0 true
        (.leaf leaf_adv350Common_10_9)
        (.split 1 true
          (.leaf leaf_adv350Common_10_10)
          (.leaf leaf_adv350Common_10_11))))

private theorem support_adv350Common_10 : ∀ j, ((model_adv350Common_10.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_10_0_valid : leaf_adv350Common_10_0.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_10_0 (by decide +kernel)
private theorem leaf_adv350Common_10_1_valid : leaf_adv350Common_10_1.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_10_1 (by decide +kernel)
private theorem leaf_adv350Common_10_2_valid : leaf_adv350Common_10_2.Valid model_adv350Common_10 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_10_2 (by decide +kernel)
private theorem leaf_adv350Common_10_3_valid : leaf_adv350Common_10_3.Valid model_adv350Common_10 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false false) leaf_adv350Common_10_3 (by decide +kernel)
private theorem leaf_adv350Common_10_4_valid : leaf_adv350Common_10_4.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_10_4 (by decide +kernel)
private theorem leaf_adv350Common_10_5_valid : leaf_adv350Common_10_5.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_10_5 (by decide +kernel)
private theorem leaf_adv350Common_10_6_valid : leaf_adv350Common_10_6.Valid model_adv350Common_10 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_10_6 (by decide +kernel)
private theorem leaf_adv350Common_10_7_valid : leaf_adv350Common_10_7.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_adv350Common_10_7 (by decide +kernel)
private theorem leaf_adv350Common_10_8_valid : leaf_adv350Common_10_8.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_adv350Common_10_8 (by decide +kernel)
private theorem leaf_adv350Common_10_9_valid : leaf_adv350Common_10_9.Valid model_adv350Common_10 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_adv350Common_10_9 (by decide +kernel)
private theorem leaf_adv350Common_10_10_valid : leaf_adv350Common_10_10.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_10_10 (by decide +kernel)
private theorem leaf_adv350Common_10_11_valid : leaf_adv350Common_10_11.Valid model_adv350Common_10 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_10_11 (by decide +kernel)

private theorem valid_adv350Common_10 : tree_adv350Common_10.Valid model_adv350Common_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_10_0_valid,leaf_adv350Common_10_1_valid⟩,leaf_adv350Common_10_2_valid⟩,⟨leaf_adv350Common_10_3_valid,⟨leaf_adv350Common_10_4_valid,leaf_adv350Common_10_5_valid⟩⟩⟩,⟨⟨leaf_adv350Common_10_6_valid,⟨leaf_adv350Common_10_7_valid,leaf_adv350Common_10_8_valid⟩⟩,⟨leaf_adv350Common_10_9_valid,⟨leaf_adv350Common_10_10_valid,leaf_adv350Common_10_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_10 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_10.orders model_adv350Common_10.signs := by
    simpa only [model_adv350Common_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_10.orders model_adv350Common_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_10.orders model_adv350Common_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_10.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_9_0_valid
    · exact cap_adv350Common_9_3_valid
    · exact cap_adv350Common_9_1_valid
    · exact cap_adv350Common_10_3_valid
    · exact cap_adv350Common_9_2_valid
    · exact cap_adv350Common_9_4_valid
    · exact cap_adv350Common_9_6_valid
    · exact cap_adv350Common_9_5_valid
  have hExtra : model_adv350Common_10.extra.eval (chartPoint p X)≤model_adv350Common_10.extra.bound := by
    simp only [model_adv350Common_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_10.signs i (model_adv350Common_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_10 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_10 valid_adv350Common_10
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 11) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 11 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 11 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_0 p ha hb X h
  · exact middlePrimal_replay_adv350Common_1 p ha hb X h
  · exact middlePrimal_replay_adv350Common_2 p ha hb X h
  · exact middlePrimal_replay_adv350Common_3 p ha hb X h
  · exact middlePrimal_replay_adv350Common_4 p ha hb X h
  · exact middlePrimal_replay_adv350Common_5 p ha hb X h
  · exact middlePrimal_replay_adv350Common_6 p ha hb X h
  · exact middlePrimal_replay_adv350Common_7 p ha hb X h
  · exact middlePrimal_replay_adv350Common_8 p ha hb X h
  · exact middlePrimal_replay_adv350Common_9 p ha hb X h
  · exact middlePrimal_replay_adv350Common_10 p ha hb X h

#print axioms solution
