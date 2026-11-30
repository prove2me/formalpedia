-- Prove2me | solution 1 for Hlawka350.advCommonp37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:16.550412+00:00
-- url     : https://prove2.me/submissions/bc6b73ee-d6af-4b6a-a4de-4c9be4d3e745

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

private def model_adv350Common_145 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 269703175042272479360450063208700340955828270712935375371418926816494258658972 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_145_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3425104848932570660757627404171170838876885698378036214928621817924612054549334973315206515259564484319941088276445591498125040032412324769225284372216839728066988639616725793668717957731057660346028364059477445613992948642087682669004206048698403 (-230875701353518618551/50000000000000000000:ℚ) true)

private def tree_adv350Common_145 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_145_0

private theorem support_adv350Common_145 : ∀ j, ((model_adv350Common_145.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_145_0_valid : leaf_adv350Common_145_0.Valid model_adv350Common_145 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_145) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_145_0 (by decide +kernel)

private theorem valid_adv350Common_145 : tree_adv350Common_145.Valid model_adv350Common_145 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_145_0_valid

theorem middlePrimal_replay_adv350Common_145 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_145.orders model_adv350Common_145.signs := by
    simpa only [model_adv350Common_145,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_145.orders model_adv350Common_145.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_145.orders model_adv350Common_145.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_145.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_145.extra.eval (chartPoint p X)≤model_adv350Common_145.extra.bound := by
    simp only [model_adv350Common_145,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_145.signs i (model_adv350Common_145.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_145 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_145,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_145 valid_adv350Common_145

private def model_adv350Common_146 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 3485831836546303049174983497281828902648577792843420 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_146_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3580658451518095901268799274723790093212856846844707728725740647545102417592659975244963015424810029845739186171231865805592302828441408696336293240689820950488186739729893898558434811167407516907515961833291534645403275016312309063214136131416099 (-2319356235255056392581/500000000000000000000:ℚ) true)

private def tree_adv350Common_146 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_146_0

private theorem support_adv350Common_146 : ∀ j, ((model_adv350Common_146.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_146_0_valid : leaf_adv350Common_146_0.Valid model_adv350Common_146 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_146) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_146_0 (by decide +kernel)

private theorem valid_adv350Common_146 : tree_adv350Common_146.Valid model_adv350Common_146 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_146_0_valid

theorem middlePrimal_replay_adv350Common_146 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_146.orders model_adv350Common_146.signs := by
    simpa only [model_adv350Common_146,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_146.orders model_adv350Common_146.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_146.orders model_adv350Common_146.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_146.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_146.extra.eval (chartPoint p X)≤model_adv350Common_146.extra.bound := by
    simp only [model_adv350Common_146,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_146.signs i (model_adv350Common_146.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_146 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_146,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_146 valid_adv350Common_146

private def model_adv350Common_147 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_147_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2059834598078392834256100699859140169883390796695690586455069734120642174675176959878505758568539190816993100713925076507880059239650342595083216763456181132750609991712652613498929163978930204325727421899053510607527483603239411614903165423923200 (-987169356369838157553/250000000000000000000:ℚ) true)

private def tree_adv350Common_147 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_147_0

private theorem support_adv350Common_147 : ∀ j, ((model_adv350Common_147.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_147_0_valid : leaf_adv350Common_147_0.Valid model_adv350Common_147 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_147) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_147_0 (by decide +kernel)

private theorem valid_adv350Common_147 : tree_adv350Common_147.Valid model_adv350Common_147 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_147_0_valid

theorem middlePrimal_replay_adv350Common_147 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_147.orders model_adv350Common_147.signs := by
    simpa only [model_adv350Common_147,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_147.orders model_adv350Common_147.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_147.orders model_adv350Common_147.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_147.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_147.extra.eval (chartPoint p X)≤model_adv350Common_147.extra.bound := by
    simp only [model_adv350Common_147,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_147.signs i (model_adv350Common_147.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_147 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_147,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_147 valid_adv350Common_147

private def model_adv350Common_148 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_148_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 304028748622254509949005129116451260349524364458075749419501800559606905750815595984923005551718122472395926390398359632631737467708549541260821785824345173310674978391906816125672949487561749368115987823811025608782704546820534272 (-1853132107580844234891/500000000000000000000:ℚ) true)

private def tree_adv350Common_148 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_148_0

private theorem support_adv350Common_148 : ∀ j, ((model_adv350Common_148.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_148_0_valid : leaf_adv350Common_148_0.Valid model_adv350Common_148 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_148) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_148_0 (by decide +kernel)

private theorem valid_adv350Common_148 : tree_adv350Common_148.Valid model_adv350Common_148 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_148_0_valid

theorem middlePrimal_replay_adv350Common_148 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_148.orders model_adv350Common_148.signs := by
    simpa only [model_adv350Common_148,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_148.orders model_adv350Common_148.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_148.orders model_adv350Common_148.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_148.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_148.extra.eval (chartPoint p X)≤model_adv350Common_148.extra.bound := by
    simp only [model_adv350Common_148,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_148.signs i (model_adv350Common_148.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_148 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_148,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_148 valid_adv350Common_148

private def model_adv350Common_149 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 36529542296338008346482708 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_149_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 7486609874952861749368936712609418009580629569326871381100464229074371637299494943033876916470904439142075046726399019134988994296871356592747625999578032294323630681747322969899261952 (-460388378955505253493/100000000000000000000:ℚ) true)

private def tree_adv350Common_149 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_149_0

private theorem support_adv350Common_149 : ∀ j, ((model_adv350Common_149.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_149_0_valid : leaf_adv350Common_149_0.Valid model_adv350Common_149 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_149) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_149_0 (by decide +kernel)

private theorem valid_adv350Common_149 : tree_adv350Common_149.Valid model_adv350Common_149 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_149_0_valid

theorem middlePrimal_replay_adv350Common_149 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_149.orders model_adv350Common_149.signs := by
    simpa only [model_adv350Common_149,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_149.orders model_adv350Common_149.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_149.orders model_adv350Common_149.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_149.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_149.extra.eval (chartPoint p X)≤model_adv350Common_149.extra.bound := by
    simp only [model_adv350Common_149,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_149.signs i (model_adv350Common_149.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_149 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_149,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_149 valid_adv350Common_149

private def model_adv350Common_150 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_150_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1536906010999272880250154235308636363695615038932299173065599286793597272544457555227941327695632770897119281848726420282100811343835199738925610110071759750049498626983748304155187464901085904703461107305424784838800325896058886232457705227665408 (-109839310696862241399/25000000000000000000:ℚ) true)

private def tree_adv350Common_150 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_150_0

private theorem support_adv350Common_150 : ∀ j, ((model_adv350Common_150.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_150_0_valid : leaf_adv350Common_150_0.Valid model_adv350Common_150 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_150) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_150_0 (by decide +kernel)

private theorem valid_adv350Common_150 : tree_adv350Common_150.Valid model_adv350Common_150 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_150_0_valid

theorem middlePrimal_replay_adv350Common_150 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_150.orders model_adv350Common_150.signs := by
    simpa only [model_adv350Common_150,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_150.orders model_adv350Common_150.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_150.orders model_adv350Common_150.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_150.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_150.extra.eval (chartPoint p X)≤model_adv350Common_150.extra.bound := by
    simp only [model_adv350Common_150,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_150.signs i (model_adv350Common_150.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_150 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_150,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_150 valid_adv350Common_150

private def model_adv350Common_151 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 175610103500405172698474525158787187722595928536018157306200629451153997449720 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_151_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 540215779871980127025770952064477660163286636811197783452542341667013556167232901960517780505656985617075482757079969391726426556307959171839455032287090915942263725548764655418927306591197176468514391531057975959415765553370993308831652529135616 (-1099856951361928503843/250000000000000000000:ℚ) true)

private def tree_adv350Common_151 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_151_0

private theorem support_adv350Common_151 : ∀ j, ((model_adv350Common_151.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_151_0_valid : leaf_adv350Common_151_0.Valid model_adv350Common_151 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_151) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_151_0 (by decide +kernel)

private theorem valid_adv350Common_151 : tree_adv350Common_151.Valid model_adv350Common_151 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_151_0_valid

theorem middlePrimal_replay_adv350Common_151 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_151.orders model_adv350Common_151.signs := by
    simpa only [model_adv350Common_151,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_151.orders model_adv350Common_151.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_151.orders model_adv350Common_151.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_151.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_151.extra.eval (chartPoint p X)≤model_adv350Common_151.extra.bound := by
    simp only [model_adv350Common_151,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_151.signs i (model_adv350Common_151.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_151 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_151,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_151 valid_adv350Common_151

private def model_adv350Common_152 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_152_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3531336967949709497031647426636980177859042068765708675810433535525267510881910661207308404444771853273996290165349081100430432807360115749699295928307966432707092326004687237381427200 (-373556810672664123/100000000000000000:ℚ) true)

private def tree_adv350Common_152 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_152_0

private theorem support_adv350Common_152 : ∀ j, ((model_adv350Common_152.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_152_0_valid : leaf_adv350Common_152_0.Valid model_adv350Common_152 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_152) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_152_0 (by decide +kernel)

private theorem valid_adv350Common_152 : tree_adv350Common_152.Valid model_adv350Common_152 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_152_0_valid

theorem middlePrimal_replay_adv350Common_152 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_152.orders model_adv350Common_152.signs := by
    simpa only [model_adv350Common_152,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_152.orders model_adv350Common_152.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_152.orders model_adv350Common_152.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_152.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_152.extra.eval (chartPoint p X)≤model_adv350Common_152.extra.bound := by
    simp only [model_adv350Common_152,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_152.signs i (model_adv350Common_152.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_152 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_152,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_152 valid_adv350Common_152

private def model_adv350Common_153 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_153_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29291729933667834601310537786299817376505656942939942806423047235217392207122767930275680333694349866813021366183259447532106976129137024071090251169550411925231965739488840365607437672570687694716928 (-416482546499424123/100000000000000000:ℚ) true)

private def tree_adv350Common_153 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_153_0

private theorem support_adv350Common_153 : ∀ j, ((model_adv350Common_153.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_153_0_valid : leaf_adv350Common_153_0.Valid model_adv350Common_153 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_153) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_153_0 (by decide +kernel)

private theorem valid_adv350Common_153 : tree_adv350Common_153.Valid model_adv350Common_153 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_153_0_valid

theorem middlePrimal_replay_adv350Common_153 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_153.orders model_adv350Common_153.signs := by
    simpa only [model_adv350Common_153,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_153.orders model_adv350Common_153.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_153.orders model_adv350Common_153.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_153.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_153.extra.eval (chartPoint p X)≤model_adv350Common_153.extra.bound := by
    simp only [model_adv350Common_153,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_153.signs i (model_adv350Common_153.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_153 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_153,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_153 valid_adv350Common_153

private def model_adv350Common_154 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_154_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3565309229279165589364294859048512658535099415535307713183941211330017667636039495896597825432795672825526443656295588422686806862700793425294576531605234168626376054830527953959806364854493519133113256606356833444821561992430318995174102185300003 (-18479580229680634647/4000000000000000000:ℚ) true)

private def tree_adv350Common_154 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_154_0

private theorem support_adv350Common_154 : ∀ j, ((model_adv350Common_154.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_154_0_valid : leaf_adv350Common_154_0.Valid model_adv350Common_154 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_154) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_154_0 (by decide +kernel)

private theorem valid_adv350Common_154 : tree_adv350Common_154.Valid model_adv350Common_154 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_154_0_valid

theorem middlePrimal_replay_adv350Common_154 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_154.orders model_adv350Common_154.signs := by
    simpa only [model_adv350Common_154,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_154.orders model_adv350Common_154.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_154.orders model_adv350Common_154.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_154.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_154.extra.eval (chartPoint p X)≤model_adv350Common_154.extra.bound := by
    simp only [model_adv350Common_154,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_154.signs i (model_adv350Common_154.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_154 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_154,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_154 valid_adv350Common_154

private def model_adv350Common_155 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_155_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3565309229279165578465189294253615410439086409110886703158026107479844980484964980656668452572141653162215395112692591272711287922406294729583042451467103170887592605665032443776286613296393364831870835225799727341818456067419533689248313149509667 (-11549737566770294007/2500000000000000000:ℚ) true)

private def tree_adv350Common_155 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_155_0

private theorem support_adv350Common_155 : ∀ j, ((model_adv350Common_155.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_155_0_valid : leaf_adv350Common_155_0.Valid model_adv350Common_155 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_155) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_155_0 (by decide +kernel)

private theorem valid_adv350Common_155 : tree_adv350Common_155.Valid model_adv350Common_155 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_155_0_valid

theorem middlePrimal_replay_adv350Common_155 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_155.orders model_adv350Common_155.signs := by
    simpa only [model_adv350Common_155,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_155.orders model_adv350Common_155.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_155.orders model_adv350Common_155.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_155.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_155.extra.eval (chartPoint p X)≤model_adv350Common_155.extra.bound := by
    simp only [model_adv350Common_155,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_155.signs i (model_adv350Common_155.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_155 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_155,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_155 valid_adv350Common_155

private def model_adv350Common_156 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2230074524429507164150905969885475178744450743980604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_156_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2740516998083505884126532235363624222003388084178938732554029701049800879095086586073976673917699223241984113327865279530607264827918371802621780083841438220012300000096752409299758257373525703161807840680348673941184080390703033709590156207337472 (-228823903093501413231/50000000000000000000:ℚ) true)

private def tree_adv350Common_156 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_156_0

private theorem support_adv350Common_156 : ∀ j, ((model_adv350Common_156.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_156_0_valid : leaf_adv350Common_156_0.Valid model_adv350Common_156 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_156) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_156_0 (by decide +kernel)

private theorem valid_adv350Common_156 : tree_adv350Common_156.Valid model_adv350Common_156 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_156_0_valid

theorem middlePrimal_replay_adv350Common_156 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_156.orders model_adv350Common_156.signs := by
    simpa only [model_adv350Common_156,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_156.orders model_adv350Common_156.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_156.orders model_adv350Common_156.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_156.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_156.extra.eval (chartPoint p X)≤model_adv350Common_156.extra.bound := by
    simp only [model_adv350Common_156,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_156.signs i (model_adv350Common_156.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_156 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_156,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_156 valid_adv350Common_156

private def model_adv350Common_157 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 932575180127253949123918449125824422347057437890172 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_157_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 148002418693604710532259980600414445432427628472490056031797600999112362630008612628980918237248049076762365601740998111460206199440934614771703404623700341070314464920632938887499892942301854337861279935255304867840 (-2178017460717419463/500000000000000000:ℚ) true)

private def tree_adv350Common_157 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_157_0

private theorem support_adv350Common_157 : ∀ j, ((model_adv350Common_157.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_157_0_valid : leaf_adv350Common_157_0.Valid model_adv350Common_157 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_157) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_157_0 (by decide +kernel)

private theorem valid_adv350Common_157 : tree_adv350Common_157.Valid model_adv350Common_157 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_157_0_valid

theorem middlePrimal_replay_adv350Common_157 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_157.orders model_adv350Common_157.signs := by
    simpa only [model_adv350Common_157,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_157.orders model_adv350Common_157.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_157.orders model_adv350Common_157.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_157.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_157.extra.eval (chartPoint p X)≤model_adv350Common_157.extra.bound := by
    simp only [model_adv350Common_157,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_157.signs i (model_adv350Common_157.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_157 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_157,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_157 valid_adv350Common_157

private def model_adv350Common_158 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 37976105416368781363829184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_158_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 16 3329044286947523598071570217094235802158377772438881768966078315180474842450426046264134946656975373652890265784254122410383644100036512349228489720422838503475848470414092815315741757043952128168770496843316332060339619587151598684127653727809570 (-2266221088109787513/500000000000000000:ℚ) true)

private def tree_adv350Common_158 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_158_0

private theorem support_adv350Common_158 : ∀ j, ((model_adv350Common_158.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_158_0_valid : leaf_adv350Common_158_0.Valid model_adv350Common_158 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_158) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_158_0 (by decide +kernel)

private theorem valid_adv350Common_158 : tree_adv350Common_158.Valid model_adv350Common_158 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_158_0_valid

theorem middlePrimal_replay_adv350Common_158 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_158.orders model_adv350Common_158.signs := by
    simpa only [model_adv350Common_158,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_158.orders model_adv350Common_158.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_158.orders model_adv350Common_158.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_158.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_158.extra.eval (chartPoint p X)≤model_adv350Common_158.extra.bound := by
    simp only [model_adv350Common_158,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_158.signs i (model_adv350Common_158.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_158 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_158,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_158 valid_adv350Common_158

private def model_adv350Common_159 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 36344588610688539722063616 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_159_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 16 3159469803529505074105916607060131579215343150984048852882249973960133915684201143216734031898732807954372364146101220522502700971468925038232382070488006724986519315961702957185549766855487642110371387442607795770530257027938082024890869331582976 (-1151984336157556464747/250000000000000000000:ℚ) true)

private def tree_adv350Common_159 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_159_0

private theorem support_adv350Common_159 : ∀ j, ((model_adv350Common_159.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_159_0_valid : leaf_adv350Common_159_0.Valid model_adv350Common_159 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_159) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_159_0 (by decide +kernel)

private theorem valid_adv350Common_159 : tree_adv350Common_159.Valid model_adv350Common_159 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_159_0_valid

theorem middlePrimal_replay_adv350Common_159 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_159.orders model_adv350Common_159.signs := by
    simpa only [model_adv350Common_159,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_159.orders model_adv350Common_159.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_159.orders model_adv350Common_159.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_159.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_159.extra.eval (chartPoint p X)≤model_adv350Common_159.extra.bound := by
    simp only [model_adv350Common_159,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_159.signs i (model_adv350Common_159.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_159 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_159,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_159 valid_adv350Common_159

private def model_adv350Common_160 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_160_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3565309229279165578465189294253603997769046532563285842209356874683810373392864548659366499102156496762627189406330051936522914200597305319495409394497665764959993795558497427488699335115418368194349417329517690013093290435175442981551155565580323 (-11549737561765071117/2500000000000000000:ℚ) true)

private def tree_adv350Common_160 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_160_0

private theorem support_adv350Common_160 : ∀ j, ((model_adv350Common_160.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_160_0_valid : leaf_adv350Common_160_0.Valid model_adv350Common_160 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_160) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_160_0 (by decide +kernel)

private theorem valid_adv350Common_160 : tree_adv350Common_160.Valid model_adv350Common_160 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_160_0_valid

theorem middlePrimal_replay_adv350Common_160 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_160.orders model_adv350Common_160.signs := by
    simpa only [model_adv350Common_160,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_160.orders model_adv350Common_160.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_160.orders model_adv350Common_160.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_160.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_160.extra.eval (chartPoint p X)≤model_adv350Common_160.extra.bound := by
    simp only [model_adv350Common_160,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_160.signs i (model_adv350Common_160.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_160 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_160,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_160 valid_adv350Common_160

private def model_adv350Common_161 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 891911332263656569312464983638919584979967437825260 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_161_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 818720978751801511511222957738285818483792097317329155345032053150692946087035782600347851208588369603885319474520855623902183008400152603000784267975271286464968887832865513736931781823097886002261089159840151484613363216125587490 (-16987144581203041287/4000000000000000000:ℚ) true)

private def tree_adv350Common_161 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_161_0

private theorem support_adv350Common_161 : ∀ j, ((model_adv350Common_161.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_161_0_valid : leaf_adv350Common_161_0.Valid model_adv350Common_161 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_161) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_161_0 (by decide +kernel)

private theorem valid_adv350Common_161 : tree_adv350Common_161.Valid model_adv350Common_161 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_161_0_valid

theorem middlePrimal_replay_adv350Common_161 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_161.orders model_adv350Common_161.signs := by
    simpa only [model_adv350Common_161,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_161.orders model_adv350Common_161.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_161.orders model_adv350Common_161.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_161.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_161.extra.eval (chartPoint p X)≤model_adv350Common_161.extra.bound := by
    simp only [model_adv350Common_161,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_161.signs i (model_adv350Common_161.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_161 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_161,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_161 valid_adv350Common_161
private def cap_adv350Common_162_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_162_0_valid : cap_adv350Common_162_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_162_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_162_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_162_1_valid : cap_adv350Common_162_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_162_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_162_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_162_2_valid : cap_adv350Common_162_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_162_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_162 : ChartReplay 64 13 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1108286600261622809922227535823135964856605275964282188623684866995822539647248549335517118374772499976735980518104559468176287915674293957141368963369989224654870034683593197719272614156435260734794640349591962713796315425297648289289738437597990318505862044684425943393774576134089165209998688899272680343037267159344455882475098942788 j.val
  caps := ![cap_adv350Common_162_0,cap_adv350Common_162_1,cap_adv350Common_162_2]
  extra := asRow 0 0

private def leaf_adv350Common_162_0 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2372944030864504260154707413388171831297514482001477768654781357915462395596466831635465197553030581482138927394519045966081495934459851321057691162072142235793106414615283667461533768911161444863451968782868127486956828237371284091487736737542656 (-2312419800078100309491/500000000000000000000:ℚ) true)
private def leaf_adv350Common_162_1 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2616136128549311305620045874438649424195525415453543681809303808377568207071399106292812571165980678172351343843042309206841345585789653497014000334275387684565601676689833728433208348529592020989860708758736744765190822931751572580903363481911809 (-142671134681087317521/31250000000000000000:ℚ) true)
private def leaf_adv350Common_162_2 : ReplayLeaf 13 3 := (decodeReplayLeaf 16 2457284463512647529600707560440620752363645993531382452877076144144132916315505557701849386994936413597078220795285289104144078967488722593065344809977580635985543225253210978664084036998298326641097576814605182841414417745842990469315069963878914 (-463501476526227047133/100000000000000000000:ℚ) true)

private def tree_adv350Common_162 : ChartTree 13 3 :=
  .split 1 false
    (.leaf leaf_adv350Common_162_0)
    (.split 1 true
      (.leaf leaf_adv350Common_162_1)
      (.leaf leaf_adv350Common_162_2))

private theorem support_adv350Common_162 : ∀ j, ((model_adv350Common_162.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_162_0_valid : leaf_adv350Common_162_0.Valid model_adv350Common_162 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_162) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350Common_162_0 (by decide +kernel)
private theorem leaf_adv350Common_162_1_valid : leaf_adv350Common_162_1.Valid model_adv350Common_162 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_162) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_adv350Common_162_1 (by decide +kernel)
private theorem leaf_adv350Common_162_2_valid : leaf_adv350Common_162_2.Valid model_adv350Common_162 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_162) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_adv350Common_162_2 (by decide +kernel)

private theorem valid_adv350Common_162 : tree_adv350Common_162.Valid model_adv350Common_162 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_162_0_valid,⟨leaf_adv350Common_162_1_valid,leaf_adv350Common_162_2_valid⟩⟩

theorem middlePrimal_replay_adv350Common_162 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_162.orders model_adv350Common_162.signs := by
    simpa only [model_adv350Common_162,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_162.orders model_adv350Common_162.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_162.orders model_adv350Common_162.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_162.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_162_0_valid
    · exact cap_adv350Common_162_1_valid
    · exact cap_adv350Common_162_2_valid
  have hExtra : model_adv350Common_162.extra.eval (chartPoint p X)≤model_adv350Common_162.extra.bound := by
    simp only [model_adv350Common_162,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_162.signs i (model_adv350Common_162.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_162 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_162,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_162 valid_adv350Common_162
private def cap_adv350Common_163_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_163_3_valid : cap_adv350Common_163_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_163_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_163_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_163_4_valid : cap_adv350Common_163_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_163_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_163_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_163_5_valid : cap_adv350Common_163_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_163_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_163 : ChartReplay 64 35 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 677063160537230604740105308278315895272474929580290902442407095159180725150794486609726933761182300107430690118800790977072742188576991647826648782456625008998161679241111566488730442618465505915117254499006354213160207807537649050607149887705436887644353312736836026619685472098463553107228824395544426835319502320153629710807189278633564191878021748532770636449746249337324173278661666521291804683830885455196471548984193855291766190672781957331899647209462073805184451395634427383709420846909350694572724277569104242882750157583645578008532669680514697258515957496001068577678201034913231312647424877829499745764769971794360946410317206180738464919811161325869721140340629151231052648627378888439821619042835838093313700676127173360322076994753222395578664324062769715267784113743298984297960906484077060200113080201121853218788901068410243778498383929693672224627797441313529607680664800031435188134981 j.val
  caps := ![cap_adv350Common_162_0,cap_adv350Common_162_1,cap_adv350Common_162_2,cap_adv350Common_163_3,cap_adv350Common_163_4,cap_adv350Common_163_5]
  extra := asRow 0 0

private def leaf_adv350Common_163_0 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2658790296858393842690079474618823652893460681330751054732036058054604136772573006140956522353583614861650041013648137005445534609329988598263703174639191644021641143574378616748442818448054561834983115020407953889479802711897217807746967579443333 (-1155315317754307183761/250000000000000000000:ℚ) true)
private def leaf_adv350Common_163_1 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2671416677078748074915484140119851370258904914181907695736238992564015107534886784829299552497882343707590430331789924850546447507583924717526916611894749910467099510103364503787716087938244240786260714060390009213629608252398624852543143521173639 (-2270246045565731960859/500000000000000000000:ℚ) true)
private def leaf_adv350Common_163_2 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2447328076087102611403778135062998995197848437143263634809398974730383701913700315163411113639136421613594928680688461963773227398075735376993570922569858053727098525820965855637188322410973366075622635968665378934929486178581612403865974277513345 (-1156128772835332280523/250000000000000000000:ℚ) true)
private def leaf_adv350Common_163_3 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2518653143641687216471924711782265207935594221708502263655697165387127696686733763628972986298437558975854650320221166706544700089184133906512715456253395001000647411266656771415548794239318023769874100512790640162376010573722047017037378728120451 (-1136839049638280977113/250000000000000000000:ℚ) true)
private def leaf_adv350Common_163_4 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1595328392485439355186408780544709751410721894354317787581352720730584296404438289342455361833222281736500242409112818518905405910600584945743591051497514226515937786119524672704718314853132963990934333579793468821054042684781528920359385621106946 (-115670993231524196223/25000000000000000000:ℚ) true)
private def leaf_adv350Common_163_5 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 762665169331186360836787368312031825242635014518879284642511140457019000617730972668861605537007866913562112047777589961244621012560612318989875820854358044082643015256408086395108850967045751965803201470724427835401077751824260858664070246658562 (-2291420217056504439453/500000000000000000000:ℚ) true)
private def leaf_adv350Common_163_6 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3347034589887432695167544162723021550074343632147357699686241108180797436955292392442181615973555515167318848936235838313188466313225514271931836087990619331830171785353477725529272937637557270543181002097046563932835917169435919505463419119194245 (-23064172453954911/5000000000000000:ℚ) true)
private def leaf_adv350Common_163_7 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2982370309542392514409238082298363037339604446724663816435210483422253943513648554053418209690095439720648348329471828183519585779115647391380429948946099855763780997100564967358357891704654144706275366464697467038756032564864391618168381989040263 (-2233630466951048844177/500000000000000000000:ℚ) true)
private def leaf_adv350Common_163_8 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2784836164387092888085859595873535832664803499632657744622055364059217661392923359464066648195789668984876821183029316699688032616698190537298023743677090626224046818923588260164771504049291309114353132674455987079192316628631567343596851054354561 (-141952160578831366101/31250000000000000000:ℚ) true)
private def leaf_adv350Common_163_9 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2968813194323092243433449990233271830094745809982064773123571289721411456805368878447601282079698186706070750941247817189467421064036687379959007589647265495244087083340953261316153785957568734654480902676837781432360922334286444006664829413179523 (-2235383348675763252993/500000000000000000000:ℚ) true)
private def leaf_adv350Common_163_10 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1435140389634405292897883986215749883932859414247128622615872210420500285962973266004091519628724991455503164369601890360892453111848111933481807839575620464682798413212583155182068977976270689710770620324664688493177292683305465649186310217408770 (-46370074704508661697/10000000000000000000:ℚ) true)
private def leaf_adv350Common_163_11 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 909816474651863299114333474590510628189006935569838005184569531827654774137960334904852051239919320987189562447109955711865263444878605609458458419386428616893591089109534268417366738643554656306339495248485545743683853440876396436711150829752834 (-2291579601283721478603/500000000000000000000:ℚ) true)

private def tree_adv350Common_163 : ChartTree 35 6 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_adv350Common_163_0)
      (.split 1 true
        (.leaf leaf_adv350Common_163_1)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_163_2)
            (.split 0 true
              (.leaf leaf_adv350Common_163_3)
              (.leaf leaf_adv350Common_163_4)))
          (.leaf leaf_adv350Common_163_5))))
    (.split 1 false
      (.leaf leaf_adv350Common_163_6)
      (.split 1 true
        (.leaf leaf_adv350Common_163_7)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_163_8)
            (.split 0 true
              (.leaf leaf_adv350Common_163_9)
              (.leaf leaf_adv350Common_163_10)))
          (.leaf leaf_adv350Common_163_11))))

private theorem support_adv350Common_163 : ∀ j, ((model_adv350Common_163.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_163_0_valid : leaf_adv350Common_163_0.Valid model_adv350Common_163 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_adv350Common_163_0 (by decide +kernel)
private theorem leaf_adv350Common_163_1_valid : leaf_adv350Common_163_1.Valid model_adv350Common_163 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_163_1 (by decide +kernel)
private theorem leaf_adv350Common_163_2_valid : leaf_adv350Common_163_2.Valid model_adv350Common_163 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_163_2 (by decide +kernel)
private theorem leaf_adv350Common_163_3_valid : leaf_adv350Common_163_3.Valid model_adv350Common_163 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_163_3 (by decide +kernel)
private theorem leaf_adv350Common_163_4_valid : leaf_adv350Common_163_4.Valid model_adv350Common_163 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_163_4 (by decide +kernel)
private theorem leaf_adv350Common_163_5_valid : leaf_adv350Common_163_5.Valid model_adv350Common_163 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_163_5 (by decide +kernel)
private theorem leaf_adv350Common_163_6_valid : leaf_adv350Common_163_6.Valid model_adv350Common_163 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv350Common_163_6 (by decide +kernel)
private theorem leaf_adv350Common_163_7_valid : leaf_adv350Common_163_7.Valid model_adv350Common_163 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_163_7 (by decide +kernel)
private theorem leaf_adv350Common_163_8_valid : leaf_adv350Common_163_8.Valid model_adv350Common_163 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_163_8 (by decide +kernel)
private theorem leaf_adv350Common_163_9_valid : leaf_adv350Common_163_9.Valid model_adv350Common_163 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_163_9 (by decide +kernel)
private theorem leaf_adv350Common_163_10_valid : leaf_adv350Common_163_10.Valid model_adv350Common_163 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_163_10 (by decide +kernel)
private theorem leaf_adv350Common_163_11_valid : leaf_adv350Common_163_11.Valid model_adv350Common_163 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_163) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_163_11 (by decide +kernel)

private theorem valid_adv350Common_163 : tree_adv350Common_163.Valid model_adv350Common_163 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_163_0_valid,⟨leaf_adv350Common_163_1_valid,⟨⟨leaf_adv350Common_163_2_valid,⟨leaf_adv350Common_163_3_valid,leaf_adv350Common_163_4_valid⟩⟩,leaf_adv350Common_163_5_valid⟩⟩⟩,⟨leaf_adv350Common_163_6_valid,⟨leaf_adv350Common_163_7_valid,⟨⟨leaf_adv350Common_163_8_valid,⟨leaf_adv350Common_163_9_valid,leaf_adv350Common_163_10_valid⟩⟩,leaf_adv350Common_163_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_163 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_163.orders model_adv350Common_163.signs := by
    simpa only [model_adv350Common_163,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_163.orders model_adv350Common_163.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_163.orders model_adv350Common_163.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_163.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_162_0_valid
    · exact cap_adv350Common_162_1_valid
    · exact cap_adv350Common_162_2_valid
    · exact cap_adv350Common_163_3_valid
    · exact cap_adv350Common_163_4_valid
    · exact cap_adv350Common_163_5_valid
  have hExtra : model_adv350Common_163.extra.eval (chartPoint p X)≤model_adv350Common_163.extra.bound := by
    simp only [model_adv350Common_163,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_163.signs i (model_adv350Common_163.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_163 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_163,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_163 valid_adv350Common_163

private def model_adv350Common_164 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_164_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 180898593315321555652445285191152991074063898161253190483784479343679024817455938057966158705239097539960968708505378625615614649135240583447724003918374334610071657883857286412775478156023563107194617458664212631586 (-422590224844696929453/100000000000000000000:ℚ) true)

private def tree_adv350Common_164 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_164_0

private theorem support_adv350Common_164 : ∀ j, ((model_adv350Common_164.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_164_0_valid : leaf_adv350Common_164_0.Valid model_adv350Common_164 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_164) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_164_0 (by decide +kernel)

private theorem valid_adv350Common_164 : tree_adv350Common_164.Valid model_adv350Common_164 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_164_0_valid

theorem middlePrimal_replay_adv350Common_164 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_164.orders model_adv350Common_164.signs := by
    simpa only [model_adv350Common_164,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_164.orders model_adv350Common_164.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_164.orders model_adv350Common_164.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_164.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_164.extra.eval (chartPoint p X)≤model_adv350Common_164.extra.bound := by
    simp only [model_adv350Common_164,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_164.signs i (model_adv350Common_164.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_164 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_164,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_164 valid_adv350Common_164

private def model_adv350Common_165 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_165_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 181760569833504743799958266566382813735558742580521864366268121170456460234067978126535101656398303671914778631345036054958569972632168611009714046921266988278903375761399488012567783421280303211846173423871800901633 (-422590217661473041441/100000000000000000000:ℚ) true)

private def tree_adv350Common_165 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_165_0

private theorem support_adv350Common_165 : ∀ j, ((model_adv350Common_165.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_165_0_valid : leaf_adv350Common_165_0.Valid model_adv350Common_165 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_165) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_165_0 (by decide +kernel)

private theorem valid_adv350Common_165 : tree_adv350Common_165.Valid model_adv350Common_165 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_165_0_valid

theorem middlePrimal_replay_adv350Common_165 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_165.orders model_adv350Common_165.signs := by
    simpa only [model_adv350Common_165,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_165.orders model_adv350Common_165.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_165.orders model_adv350Common_165.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_165.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_165.extra.eval (chartPoint p X)≤model_adv350Common_165.extra.bound := by
    simp only [model_adv350Common_165,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_165.signs i (model_adv350Common_165.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_165 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_165,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_165 valid_adv350Common_165
private def cap_adv350Common_166_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_166_0_valid : cap_adv350Common_166_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_166_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_166_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_166_1_valid : cap_adv350Common_166_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_166_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_166 : ChartReplay 64 11 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 327539477093282842146838785737426379438866391851448578421691302255382598608609606501266248184199513422081878834514257693200656331228646785600633984989805922270771570895900160151517040345333324080752814251793400295328109176586025578580747749906702574481982378819749372281541452560423743 j.val
  caps := ![cap_adv350Common_166_0,cap_adv350Common_166_1,cap_adv350Common_163_4,cap_adv350Common_162_2]
  extra := asRow 0 0

private def leaf_adv350Common_166_0 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 2561652069134494544390065921331315949951424363885559411482903360424490410660306470706519838038519317139961082090153946256095153241359517899185691759200820176473147397576760294637145061729976636929708755953297431552759438515195445475666615752323203 (-1156121889252242354649/250000000000000000000:ℚ) true)
private def leaf_adv350Common_166_1 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 3185089070341638329117527092607043717445932746304192459169508165337048440723415766859417256390476993599398376782200541224953077903853239566164501291417220876137162023581607312844673348742763516994138720356123348462050158248957887653041864078905473 (-563097299821581975051/125000000000000000000:ℚ) true)
private def leaf_adv350Common_166_2 : ReplayLeaf 11 4 := (decodeReplayLeaf 16 2270143122118138488939137811167045815918803035953581087108246208693398022352100574087016765898669516263086928409640234052604058831526790611170873587727087937215533761960547564785946501975102580299875370387704670482305505985860924180812495063281923 (-2316508639347797592789/500000000000000000000:ℚ) true)

private def tree_adv350Common_166 : ChartTree 11 4 :=
  .split 0 true
    (.leaf leaf_adv350Common_166_0)
    (.split 0 false
      (.leaf leaf_adv350Common_166_1)
      (.leaf leaf_adv350Common_166_2))

private theorem support_adv350Common_166 : ∀ j, ((model_adv350Common_166.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_166_0_valid : leaf_adv350Common_166_0.Valid model_adv350Common_166 ((tailRatioRanges (1:ℚ)).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_166) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true false) leaf_adv350Common_166_0 (by decide +kernel)
private theorem leaf_adv350Common_166_1_valid : leaf_adv350Common_166_1.Valid model_adv350Common_166 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_166) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350Common_166_1 (by decide +kernel)
private theorem leaf_adv350Common_166_2_valid : leaf_adv350Common_166_2.Valid model_adv350Common_166 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_166) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_adv350Common_166_2 (by decide +kernel)

private theorem valid_adv350Common_166 : tree_adv350Common_166.Valid model_adv350Common_166 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_166_0_valid,⟨leaf_adv350Common_166_1_valid,leaf_adv350Common_166_2_valid⟩⟩

theorem middlePrimal_replay_adv350Common_166 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_166.orders model_adv350Common_166.signs := by
    simpa only [model_adv350Common_166,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_166.orders model_adv350Common_166.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_166.orders model_adv350Common_166.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_166.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_166_0_valid
    · exact cap_adv350Common_166_1_valid
    · exact cap_adv350Common_163_4_valid
    · exact cap_adv350Common_162_2_valid
  have hExtra : model_adv350Common_166.extra.eval (chartPoint p X)≤model_adv350Common_166.extra.bound := by
    simp only [model_adv350Common_166,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_166.signs i (model_adv350Common_166.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_166 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_166,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_166 valid_adv350Common_166
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 22) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 22 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 22 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_145 p ha hb X h
  · exact middlePrimal_replay_adv350Common_146 p ha hb X h
  · exact middlePrimal_replay_adv350Common_147 p ha hb X h
  · exact middlePrimal_replay_adv350Common_148 p ha hb X h
  · exact middlePrimal_replay_adv350Common_149 p ha hb X h
  · exact middlePrimal_replay_adv350Common_150 p ha hb X h
  · exact middlePrimal_replay_adv350Common_151 p ha hb X h
  · exact middlePrimal_replay_adv350Common_152 p ha hb X h
  · exact middlePrimal_replay_adv350Common_153 p ha hb X h
  · exact middlePrimal_replay_adv350Common_154 p ha hb X h
  · exact middlePrimal_replay_adv350Common_155 p ha hb X h
  · exact middlePrimal_replay_adv350Common_156 p ha hb X h
  · exact middlePrimal_replay_adv350Common_157 p ha hb X h
  · exact middlePrimal_replay_adv350Common_158 p ha hb X h
  · exact middlePrimal_replay_adv350Common_159 p ha hb X h
  · exact middlePrimal_replay_adv350Common_160 p ha hb X h
  · exact middlePrimal_replay_adv350Common_161 p ha hb X h
  · exact middlePrimal_replay_adv350Common_162 p ha hb X h
  · exact middlePrimal_replay_adv350Common_163 p ha hb X h
  · exact middlePrimal_replay_adv350Common_164 p ha hb X h
  · exact middlePrimal_replay_adv350Common_165 p ha hb X h
  · exact middlePrimal_replay_adv350Common_166 p ha hb X h

#print axioms solution
