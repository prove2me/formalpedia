-- Prove2me | solution 1 for Hlawka350.advCommonp66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:44:20.719236+00:00
-- url     : https://prove2.me/submissions/83f39d0f-f664-4e30-8d15-cd626c577a3f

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

private def model_adv350Common_294 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 175204799074349348629481728734763096114915306955247861677685154885204325707968 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_294_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 687505485219291201549336028690514068022454361453947094080690677319385704222333952683810016003252537448041436404887538938804777683434952163917027426348001404902532838076858385143902717731148246401437309051673984426985502048132911104 (-2216363984540012889/500000000000000000:ℚ) true)

private def tree_adv350Common_294 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_294_0

private theorem support_adv350Common_294 : ∀ j, ((model_adv350Common_294.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_294_0_valid : leaf_adv350Common_294_0.Valid model_adv350Common_294 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_294) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_294_0 (by decide +kernel)

private theorem valid_adv350Common_294 : tree_adv350Common_294.Valid model_adv350Common_294 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_294_0_valid

theorem middlePrimal_replay_adv350Common_294 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_294.orders model_adv350Common_294.signs := by
    simpa only [model_adv350Common_294,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_294.orders model_adv350Common_294.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_294.orders model_adv350Common_294.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_294.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_294.extra.eval (chartPoint p X)≤model_adv350Common_294.extra.bound := by
    simp only [model_adv350Common_294,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_294.signs i (model_adv350Common_294.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_294 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_294,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_294 valid_adv350Common_294

private def model_adv350Common_295 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 44608665183388706892300437 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_295_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 13 30954500295811247023331763794195519429401625216061847845471005299426428509435033405321641642357203813995066312494507581359077695724397846506041887282857908582738852751417977110543603607254380122697728 (-2235361948427346264051/500000000000000000000:ℚ) true)

private def tree_adv350Common_295 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_295_0

private theorem support_adv350Common_295 : ∀ j, ((model_adv350Common_295.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_295_0_valid : leaf_adv350Common_295_0.Valid model_adv350Common_295 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_295) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_295_0 (by decide +kernel)

private theorem valid_adv350Common_295 : tree_adv350Common_295.Valid model_adv350Common_295 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_295_0_valid

theorem middlePrimal_replay_adv350Common_295 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_295.orders model_adv350Common_295.signs := by
    simpa only [model_adv350Common_295,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_295.orders model_adv350Common_295.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_295.orders model_adv350Common_295.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_295.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_295.extra.eval (chartPoint p X)≤model_adv350Common_295.extra.bound := by
    simp only [model_adv350Common_295,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_295.signs i (model_adv350Common_295.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_295 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_295,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_295 valid_adv350Common_295

private def model_adv350Common_296 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_296_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 816707887856733449029567382721876039277946568500352076050538969152605088446079886726152201563085059440611352678801338291326665031910293692702901017491554312231277540940496620260437456430310154485707780978164367684905782381160730667 (-1059086011930673251581/250000000000000000000:ℚ) true)

private def tree_adv350Common_296 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_296_0

private theorem support_adv350Common_296 : ∀ j, ((model_adv350Common_296.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_296_0_valid : leaf_adv350Common_296_0.Valid model_adv350Common_296 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_296) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_296_0 (by decide +kernel)

private theorem valid_adv350Common_296 : tree_adv350Common_296.Valid model_adv350Common_296 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_296_0_valid

theorem middlePrimal_replay_adv350Common_296 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_296.orders model_adv350Common_296.signs := by
    simpa only [model_adv350Common_296,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_296.orders model_adv350Common_296.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_296.orders model_adv350Common_296.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_296.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_296.extra.eval (chartPoint p X)≤model_adv350Common_296.extra.bound := by
    simp only [model_adv350Common_296,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_296.signs i (model_adv350Common_296.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_296 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_296,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_296 valid_adv350Common_296

private def model_adv350Common_297 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_297_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 175245501118725675099947472746578278399006772615779669000799750035491080309115373195480124051600265038017685075536824994138974889805504601499664592723224795786289143890333699507535132959664480513151787724958884134955 (-1023460615655533563/250000000000000000:ℚ) true)

private def tree_adv350Common_297 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_297_0

private theorem support_adv350Common_297 : ∀ j, ((model_adv350Common_297.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_297_0_valid : leaf_adv350Common_297_0.Valid model_adv350Common_297 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_297) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_297_0 (by decide +kernel)

private theorem valid_adv350Common_297 : tree_adv350Common_297.Valid model_adv350Common_297 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_297_0_valid

theorem middlePrimal_replay_adv350Common_297 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_297.orders model_adv350Common_297.signs := by
    simpa only [model_adv350Common_297,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_297.orders model_adv350Common_297.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_297.orders model_adv350Common_297.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_297.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_297.extra.eval (chartPoint p X)≤model_adv350Common_297.extra.bound := by
    simp only [model_adv350Common_297,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_297.signs i (model_adv350Common_297.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_297 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_297,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_297 valid_adv350Common_297

private def model_adv350Common_298 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_298_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3802559292602472454741166852129007905387815086970185740865109913458876871651813234980434429451861488045080655176809362403874189896217061869098136355649501933805382398575345111122007003377672875404754133915750535289551305962660545132417471168495651 (-2308130827069515484041/500000000000000000000:ℚ) true)

private def tree_adv350Common_298 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_298_0

private theorem support_adv350Common_298 : ∀ j, ((model_adv350Common_298.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_298_0_valid : leaf_adv350Common_298_0.Valid model_adv350Common_298 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_298) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_298_0 (by decide +kernel)

private theorem valid_adv350Common_298 : tree_adv350Common_298.Valid model_adv350Common_298 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_298_0_valid

theorem middlePrimal_replay_adv350Common_298 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_298.orders model_adv350Common_298.signs := by
    simpa only [model_adv350Common_298,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_298.orders model_adv350Common_298.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_298.orders model_adv350Common_298.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_298.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_298.extra.eval (chartPoint p X)≤model_adv350Common_298.extra.bound := by
    simp only [model_adv350Common_298,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_298.signs i (model_adv350Common_298.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_298 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_298,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_298 valid_adv350Common_298

private def model_adv350Common_299 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 21380055115847895981274712771795490370360775445014060865522753701052836110437784355610699551157075281107 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_299_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2823400990516692355016215166699076626225777407692341728742451784249834230690769896011902424524428526800781315354973903817678168928837347590843527136513395743844586817637987370586008175456035265383853048039999918733784981764070886590875013893021730 (-2290549922342796671337/500000000000000000000:ℚ) true)

private def tree_adv350Common_299 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_299_0

private theorem support_adv350Common_299 : ∀ j, ((model_adv350Common_299.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_299_0_valid : leaf_adv350Common_299_0.Valid model_adv350Common_299 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_299) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_299_0 (by decide +kernel)

private theorem valid_adv350Common_299 : tree_adv350Common_299.Valid model_adv350Common_299 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_299_0_valid

theorem middlePrimal_replay_adv350Common_299 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_299.orders model_adv350Common_299.signs := by
    simpa only [model_adv350Common_299,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_299.orders model_adv350Common_299.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_299.orders model_adv350Common_299.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_299.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_299.extra.eval (chartPoint p X)≤model_adv350Common_299.extra.bound := by
    simp only [model_adv350Common_299,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_299.signs i (model_adv350Common_299.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_299 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_299,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_299 valid_adv350Common_299
private def cap_adv350Common_300_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_300_0_valid : cap_adv350Common_300_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_300_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_300_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_300_1_valid : cap_adv350Common_300_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_300_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_300_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_300_2_valid : cap_adv350Common_300_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_300_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_300_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_300_3_valid : cap_adv350Common_300_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_300_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_300_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_300_4_valid : cap_adv350Common_300_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_300_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_300 : ChartReplay 64 12 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 8525203547652446439945850167507770466934000503594319786330419516128871283026396037302012997602790753715288478049757522851881567983026511983153184928124424909318799198000872524054958764854562444223921342035131194872355136757320733392417922570613665170599498569608891640865316627538771439046800768366264261623672 j.val
  caps := ![cap_adv350Common_300_0,cap_adv350Common_300_1,cap_adv350Common_300_2,cap_adv350Common_300_3,cap_adv350Common_300_4]
  extra := asRow 0 0

private def leaf_adv350Common_300_0 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3584132174474450334859344336277887915564364320674837359595568298002318033212351889863189945485716087052111064455709528780809384739597722599462692765609607380556633193238792707416085295639590777720896826516345005714323305438641351417257960442798209 (-2205604670845310961/500000000000000000:ℚ) true)
private def leaf_adv350Common_300_1 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 3269494698459022047750106530838750600616843704332997052628223171479757538284929386105178628015839757284576084595721333562888211111894839692360191536861805480052859587760233962926655369584075649666189784166682022804575657610427371195824283285246081 (-230923287129793277637/50000000000000000000:ℚ) true)
private def leaf_adv350Common_300_2 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 2696445876707435914494269221931395719708768116661703897047054645804009930778921427255335465818539277605558900135864948940858283636698045397450118972881466560578590008627026710933354106555902348268968986993959547175040004242325330698956869998878850 (-1146323935110933347973/250000000000000000000:ℚ) true)
private def leaf_adv350Common_300_3 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 2066888289424192692671297074186003626223403726708129041812039485379955965455255228967889721541936859603440480372309302946759595575049061915697826199009722161933638257132254747942686340256392467842643339401604885156515462523817383043040230233010306 (-2315996324864471749527/500000000000000000000:ℚ) true)
private def leaf_adv350Common_300_4 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1217124630693643217870741771997019621076706315800653874304044680535582963492914161650696207036817961177897721783582164979871926343903678179910008656686251760754118649887320320283147247910209214676234318953177688360663735537414531331851227571093634 (-1154628245648233886427/250000000000000000000:ℚ) true)

private def tree_adv350Common_300 : ChartTree 12 5 :=
  .split 1 false
    (.leaf leaf_adv350Common_300_0)
    (.split 2 false
      (.leaf leaf_adv350Common_300_1)
      (.split 1 true
        (.leaf leaf_adv350Common_300_2)
        (.split 2 true
          (.leaf leaf_adv350Common_300_3)
          (.leaf leaf_adv350Common_300_4))))

private theorem support_adv350Common_300 : ∀ j, ((model_adv350Common_300.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_300_0_valid : leaf_adv350Common_300_0.Valid model_adv350Common_300 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_300) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350Common_300_0 (by decide +kernel)
private theorem leaf_adv350Common_300_1_valid : leaf_adv350Common_300_1.Valid model_adv350Common_300 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_300) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv350Common_300_1 (by decide +kernel)
private theorem leaf_adv350Common_300_2_valid : leaf_adv350Common_300_2.Valid model_adv350Common_300 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_300) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350Common_300_2 (by decide +kernel)
private theorem leaf_adv350Common_300_3_valid : leaf_adv350Common_300_3.Valid model_adv350Common_300 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_300) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_300_3 (by decide +kernel)
private theorem leaf_adv350Common_300_4_valid : leaf_adv350Common_300_4.Valid model_adv350Common_300 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_300) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_300_4 (by decide +kernel)

private theorem valid_adv350Common_300 : tree_adv350Common_300.Valid model_adv350Common_300 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_300_0_valid,⟨leaf_adv350Common_300_1_valid,⟨leaf_adv350Common_300_2_valid,⟨leaf_adv350Common_300_3_valid,leaf_adv350Common_300_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_300 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_300.orders model_adv350Common_300.signs := by
    simpa only [model_adv350Common_300,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_300.orders model_adv350Common_300.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_300.orders model_adv350Common_300.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_300.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_300_0_valid
    · exact cap_adv350Common_300_1_valid
    · exact cap_adv350Common_300_2_valid
    · exact cap_adv350Common_300_3_valid
    · exact cap_adv350Common_300_4_valid
  have hExtra : model_adv350Common_300.extra.eval (chartPoint p X)≤model_adv350Common_300.extra.bound := by
    simp only [model_adv350Common_300,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_300.signs i (model_adv350Common_300.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_300 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_300,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_300 valid_adv350Common_300

private def model_adv350Common_301 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_301_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3560041992768887090929754398518615062138471747388560445675058099078688042084550470887507311518584919012312461875944157295055025819440626341575140836575366034770339755407510329257791192321129726480614429800007068857605261079862637422778259697791010 (-444720942632228474811/100000000000000000000:ℚ) true)

private def tree_adv350Common_301 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_301_0

private theorem support_adv350Common_301 : ∀ j, ((model_adv350Common_301.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_301_0_valid : leaf_adv350Common_301_0.Valid model_adv350Common_301 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_301) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_301_0 (by decide +kernel)

private theorem valid_adv350Common_301 : tree_adv350Common_301.Valid model_adv350Common_301 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_301_0_valid

theorem middlePrimal_replay_adv350Common_301 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_301.orders model_adv350Common_301.signs := by
    simpa only [model_adv350Common_301,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_301.orders model_adv350Common_301.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_301.orders model_adv350Common_301.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_301.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_301.extra.eval (chartPoint p X)≤model_adv350Common_301.extra.bound := by
    simp only [model_adv350Common_301,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_301.signs i (model_adv350Common_301.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_301 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_301,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_301 valid_adv350Common_301

private def model_adv350Common_302 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_302_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 824783657587643730203483748647414291877718778851409791777421440270757141511617697609912285612347456514090699458495523385901133448334067852369246220116196016612540288052378373880810634863250607322431309484524205781591915474578665506 (-2139116956153072803039/500000000000000000000:ℚ) true)

private def tree_adv350Common_302 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_302_0

private theorem support_adv350Common_302 : ∀ j, ((model_adv350Common_302.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_302_0_valid : leaf_adv350Common_302_0.Valid model_adv350Common_302 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_302) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_302_0 (by decide +kernel)

private theorem valid_adv350Common_302 : tree_adv350Common_302.Valid model_adv350Common_302 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_302_0_valid

theorem middlePrimal_replay_adv350Common_302 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_302.orders model_adv350Common_302.signs := by
    simpa only [model_adv350Common_302,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_302.orders model_adv350Common_302.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_302.orders model_adv350Common_302.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_302.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_302.extra.eval (chartPoint p X)≤model_adv350Common_302.extra.bound := by
    simp only [model_adv350Common_302,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_302.signs i (model_adv350Common_302.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_302 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_302,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_302 valid_adv350Common_302

private def model_adv350Common_303 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 6305050470948399243252007469194322462648883922668854724785818622150613771011584807504630471011539757452 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_303_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2822807276762852301737863906085744190694005338608638998261971275843370819143767217339849768582294498015950682525675251168622651256129872510324146413087446693569597915333917723360774890948440985031240702096242839807167048171868836355707097384722432 (-2303600279364703521609/500000000000000000000:ℚ) true)

private def tree_adv350Common_303 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_303_0

private theorem support_adv350Common_303 : ∀ j, ((model_adv350Common_303.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_303_0_valid : leaf_adv350Common_303_0.Valid model_adv350Common_303 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_303) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_303_0 (by decide +kernel)

private theorem valid_adv350Common_303 : tree_adv350Common_303.Valid model_adv350Common_303 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_303_0_valid

theorem middlePrimal_replay_adv350Common_303 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_303.orders model_adv350Common_303.signs := by
    simpa only [model_adv350Common_303,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_303.orders model_adv350Common_303.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_303.orders model_adv350Common_303.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_303.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_303.extra.eval (chartPoint p X)≤model_adv350Common_303.extra.bound := by
    simp only [model_adv350Common_303,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_303.signs i (model_adv350Common_303.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_303 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_303,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_303 valid_adv350Common_303

private def model_adv350Common_304 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2269569710408156140320232708358246703402234870246604 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_304_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 662638911080650104100221690244315189561815433251328253816566651100811352816342087832710130823384141585224525672936542948381846082637549303726071773259120859304424513203223983677354725968663072559824051283635018517329933566333100032 (-1121864242739837045463/250000000000000000000:ℚ) true)

private def tree_adv350Common_304 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_304_0

private theorem support_adv350Common_304 : ∀ j, ((model_adv350Common_304.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_304_0_valid : leaf_adv350Common_304_0.Valid model_adv350Common_304 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_304) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_304_0 (by decide +kernel)

private theorem valid_adv350Common_304 : tree_adv350Common_304.Valid model_adv350Common_304 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_304_0_valid

theorem middlePrimal_replay_adv350Common_304 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_304.orders model_adv350Common_304.signs := by
    simpa only [model_adv350Common_304,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_304.orders model_adv350Common_304.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_304.orders model_adv350Common_304.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_304.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_304.extra.eval (chartPoint p X)≤model_adv350Common_304.extra.bound := by
    simp only [model_adv350Common_304,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_304.signs i (model_adv350Common_304.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_304 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_304,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_304 valid_adv350Common_304

private def model_adv350Common_305 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1827175163625331039729844200426947755200489491979929 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_305_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2797006410745147594630938362943181560318635669692908408798808780427910693788222033589017032571780505181426135727387979268370186894816730047050657655341196804037120585571621798784622501718891376521811060305913708259344086900860247374664650129362979 (-2301218662269058685433/500000000000000000000:ℚ) true)

private def tree_adv350Common_305 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_305_0

private theorem support_adv350Common_305 : ∀ j, ((model_adv350Common_305.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_305_0_valid : leaf_adv350Common_305_0.Valid model_adv350Common_305 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_305) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_305_0 (by decide +kernel)

private theorem valid_adv350Common_305 : tree_adv350Common_305.Valid model_adv350Common_305 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_305_0_valid

theorem middlePrimal_replay_adv350Common_305 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_305.orders model_adv350Common_305.signs := by
    simpa only [model_adv350Common_305,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_305.orders model_adv350Common_305.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_305.orders model_adv350Common_305.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_305.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_305.extra.eval (chartPoint p X)≤model_adv350Common_305.extra.bound := by
    simp only [model_adv350Common_305,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_305.signs i (model_adv350Common_305.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_305 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_305,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_305 valid_adv350Common_305

private def model_adv350Common_306 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1827175163625331039729844200426947755200489491979929 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_306_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2797006410745147594630938362943181560318635669676058401398891255712672288402864374816524811288292943410947878447496283404358256521096423240202101913734658497822310479235930078288618387189027381154449536483385488164662431334473016177389171932528674 (-2301218655087447089427/500000000000000000000:ℚ) true)

private def tree_adv350Common_306 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_306_0

private theorem support_adv350Common_306 : ∀ j, ((model_adv350Common_306.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_306_0_valid : leaf_adv350Common_306_0.Valid model_adv350Common_306 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_306) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_306_0 (by decide +kernel)

private theorem valid_adv350Common_306 : tree_adv350Common_306.Valid model_adv350Common_306 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_306_0_valid

theorem middlePrimal_replay_adv350Common_306 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_306.orders model_adv350Common_306.signs := by
    simpa only [model_adv350Common_306,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_306.orders model_adv350Common_306.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_306.orders model_adv350Common_306.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_306.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_306.extra.eval (chartPoint p X)≤model_adv350Common_306.extra.bound := by
    simp only [model_adv350Common_306,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_306.signs i (model_adv350Common_306.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_306 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_306,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_306 valid_adv350Common_306

private def model_adv350Common_307 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_307_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3802559292602472666101587330506187943765139688708691188340916704203997259835246090392757058583670510130096643221214375952232660518306946314578988899788017993419718573443056238827718709093715803314912109601204715168191461776756592712239821378400290 (-2308130819508737636163/500000000000000000000:ℚ) true)

private def tree_adv350Common_307 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_307_0

private theorem support_adv350Common_307 : ∀ j, ((model_adv350Common_307.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_307_0_valid : leaf_adv350Common_307_0.Valid model_adv350Common_307 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_307) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_307_0 (by decide +kernel)

private theorem valid_adv350Common_307 : tree_adv350Common_307.Valid model_adv350Common_307 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_307_0_valid

theorem middlePrimal_replay_adv350Common_307 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_307.orders model_adv350Common_307.signs := by
    simpa only [model_adv350Common_307,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_307.orders model_adv350Common_307.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_307.orders model_adv350Common_307.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_307.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_307.extra.eval (chartPoint p X)≤model_adv350Common_307.extra.bound := by
    simp only [model_adv350Common_307,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_307.signs i (model_adv350Common_307.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_307 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_307,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_307 valid_adv350Common_307

private def model_adv350Common_308 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_308_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3802559292602472666101587330506208201186750346194277937054187393409150612784971969580154263602968531542198183110955783943733968709613177361740495191251421308221635531303247586966465371614816972703068733369960162027042896074101416894259861794500642 (-2308130833885656480957/500000000000000000000:ℚ) true)

private def tree_adv350Common_308 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_308_0

private theorem support_adv350Common_308 : ∀ j, ((model_adv350Common_308.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_308_0_valid : leaf_adv350Common_308_0.Valid model_adv350Common_308 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_308) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_308_0 (by decide +kernel)

private theorem valid_adv350Common_308 : tree_adv350Common_308.Valid model_adv350Common_308 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_308_0_valid

theorem middlePrimal_replay_adv350Common_308 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_308.orders model_adv350Common_308.signs := by
    simpa only [model_adv350Common_308,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_308.orders model_adv350Common_308.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_308.orders model_adv350Common_308.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_308.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_308.extra.eval (chartPoint p X)≤model_adv350Common_308.extra.bound := by
    simp only [model_adv350Common_308,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_308.signs i (model_adv350Common_308.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_308 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_308,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_308 valid_adv350Common_308

private def model_adv350Common_309 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_309_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3676532309099023333755150868606325158241768920109347265623663255151360276642031649573619352048599353650888374837248388806599170068028056597308137144290245161507406093088363409547402763577600433033428705524198262855456404085176189282426772169687074 (-21179389495964019/5000000000000000:ℚ) true)

private def tree_adv350Common_309 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_309_0

private theorem support_adv350Common_309 : ∀ j, ((model_adv350Common_309.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_309_0_valid : leaf_adv350Common_309_0.Valid model_adv350Common_309 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_309) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_309_0 (by decide +kernel)

private theorem valid_adv350Common_309 : tree_adv350Common_309.Valid model_adv350Common_309 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_309_0_valid

theorem middlePrimal_replay_adv350Common_309 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_309.orders model_adv350Common_309.signs := by
    simpa only [model_adv350Common_309,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_309.orders model_adv350Common_309.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_309.orders model_adv350Common_309.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_309.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_309.extra.eval (chartPoint p X)≤model_adv350Common_309.extra.bound := by
    simp only [model_adv350Common_309,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_309.signs i (model_adv350Common_309.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_309 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_309,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_309 valid_adv350Common_309

private def model_adv350Common_310 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 7224136124760926951724303444295335278122862430267211774813316337867561833848040326698086664441707812344 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_310_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2981279802666371203717354834897097629600605737882930458039547514977599319951255533877563260823195640962879769948960238896021189858335383243464241096916666980233145327678663962301246490296862876962305170731238998607365327807036270065070137068294144 (-2307171119757263931747/500000000000000000000:ℚ) true)

private def tree_adv350Common_310 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_310_0

private theorem support_adv350Common_310 : ∀ j, ((model_adv350Common_310.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_310_0_valid : leaf_adv350Common_310_0.Valid model_adv350Common_310 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_310) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_310_0 (by decide +kernel)

private theorem valid_adv350Common_310 : tree_adv350Common_310.Valid model_adv350Common_310 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_310_0_valid

theorem middlePrimal_replay_adv350Common_310 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_310.orders model_adv350Common_310.signs := by
    simpa only [model_adv350Common_310,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_310.orders model_adv350Common_310.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_310.orders model_adv350Common_310.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_310.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_310.extra.eval (chartPoint p X)≤model_adv350Common_310.extra.bound := by
    simp only [model_adv350Common_310,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_310.signs i (model_adv350Common_310.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_310 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_310,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_310 valid_adv350Common_310

private def model_adv350Common_311 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 890001380074970502404457380662767454888022372344605 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_311_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2968107973656021124901087453399061890722516264246348250891613344670823945062959186419281746694371460337420027610410307639463154292033685034507809689197992694342024297931296000054815882233188144653990228590027940504881901159933920630034867691683840 (-454732568471400448317/100000000000000000000:ℚ) true)

private def tree_adv350Common_311 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_311_0

private theorem support_adv350Common_311 : ∀ j, ((model_adv350Common_311.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_311_0_valid : leaf_adv350Common_311_0.Valid model_adv350Common_311 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_311) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_311_0 (by decide +kernel)

private theorem valid_adv350Common_311 : tree_adv350Common_311.Valid model_adv350Common_311 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_311_0_valid

theorem middlePrimal_replay_adv350Common_311 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_311.orders model_adv350Common_311.signs := by
    simpa only [model_adv350Common_311,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_311.orders model_adv350Common_311.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_311.orders model_adv350Common_311.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_311.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_311.extra.eval (chartPoint p X)≤model_adv350Common_311.extra.bound := by
    simp only [model_adv350Common_311,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_311.signs i (model_adv350Common_311.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_311 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_311,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_311 valid_adv350Common_311

private def model_adv350Common_312 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 13504916285867871200133720410274601587848807962387677732890285642975088406334144543949493998651118095765 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_312_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3609089979464229498061050513112364928638907289597144617537493473967638673183799212970911539373009225778601287956090163168370266661819056703685520994607556912441644014089204613817334974577564873213572068655619691293228598873899167403841365724893219 (-218979107230227306081/50000000000000000000:ℚ) true)

private def tree_adv350Common_312 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_312_0

private theorem support_adv350Common_312 : ∀ j, ((model_adv350Common_312.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_312_0_valid : leaf_adv350Common_312_0.Valid model_adv350Common_312 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_312) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_312_0 (by decide +kernel)

private theorem valid_adv350Common_312 : tree_adv350Common_312.Valid model_adv350Common_312 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_312_0_valid

theorem middlePrimal_replay_adv350Common_312 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_312.orders model_adv350Common_312.signs := by
    simpa only [model_adv350Common_312,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_312.orders model_adv350Common_312.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_312.orders model_adv350Common_312.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_312.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_312.extra.eval (chartPoint p X)≤model_adv350Common_312.extra.bound := by
    simp only [model_adv350Common_312,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_312.signs i (model_adv350Common_312.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_312 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_312,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_312 valid_adv350Common_312

private def model_adv350Common_313 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_313_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3440419871550602272225502800518455155046798960245442628153069704341578083766247421645455628563073852989645040283302262885914495744557069913397694832053006390464821846696706413615107410946468077747755563349370557398685951814125985329390904293363755 (-2223149992007954485413/500000000000000000000:ℚ) true)

private def tree_adv350Common_313 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_313_0

private theorem support_adv350Common_313 : ∀ j, ((model_adv350Common_313.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_313_0_valid : leaf_adv350Common_313_0.Valid model_adv350Common_313 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_313) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_313_0 (by decide +kernel)

private theorem valid_adv350Common_313 : tree_adv350Common_313.Valid model_adv350Common_313 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_313_0_valid

theorem middlePrimal_replay_adv350Common_313 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_313.orders model_adv350Common_313.signs := by
    simpa only [model_adv350Common_313,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_313.orders model_adv350Common_313.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_313.orders model_adv350Common_313.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_313.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_313.extra.eval (chartPoint p X)≤model_adv350Common_313.extra.bound := by
    simp only [model_adv350Common_313,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_313.signs i (model_adv350Common_313.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_313 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_313,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_313 valid_adv350Common_313

private def model_adv350Common_314 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_314_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2898873146297626279435438479316990082632572098842754752761465704795126329213847240056090813257272015441449534483672475619837239249544608259707656546022604456096950169447745470701677365852442854802521910624976617444004181351225687602094302919995426 (-438566301667009318767/100000000000000000000:ℚ) true)

private def tree_adv350Common_314 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_314_0

private theorem support_adv350Common_314 : ∀ j, ((model_adv350Common_314.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_314_0_valid : leaf_adv350Common_314_0.Valid model_adv350Common_314 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_314) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_314_0 (by decide +kernel)

private theorem valid_adv350Common_314 : tree_adv350Common_314.Valid model_adv350Common_314 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_314_0_valid

theorem middlePrimal_replay_adv350Common_314 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_314.orders model_adv350Common_314.signs := by
    simpa only [model_adv350Common_314,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_314.orders model_adv350Common_314.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_314.orders model_adv350Common_314.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_314.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_314.extra.eval (chartPoint p X)≤model_adv350Common_314.extra.bound := by
    simp only [model_adv350Common_314,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_314.signs i (model_adv350Common_314.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_314 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_314,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_314 valid_adv350Common_314

private def model_adv350Common_315 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_315_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3802559292602472666101587330506177315711919124883578142952508636729029771873189523306918999528768759200809473413720725192449886419177066914503920546935244245010562470135551998678832173088105742710828575742257785690784122888295435100077162393612322 (-2308130803885656480957/500000000000000000000:ℚ) true)

private def tree_adv350Common_315 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_315_0

private theorem support_adv350Common_315 : ∀ j, ((model_adv350Common_315.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_315_0_valid : leaf_adv350Common_315_0.Valid model_adv350Common_315 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_315) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_315_0 (by decide +kernel)

private theorem valid_adv350Common_315 : tree_adv350Common_315.Valid model_adv350Common_315 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_315_0_valid

theorem middlePrimal_replay_adv350Common_315 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_315.orders model_adv350Common_315.signs := by
    simpa only [model_adv350Common_315,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_315.orders model_adv350Common_315.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_315.orders model_adv350Common_315.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_315.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_315.extra.eval (chartPoint p X)≤model_adv350Common_315.extra.bound := by
    simp only [model_adv350Common_315,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_315.signs i (model_adv350Common_315.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_315 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_315,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_315 valid_adv350Common_315

private def model_adv350Common_316 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_316_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3422177955253575597862549677760481375724290507663168619288941624910379974010283188771715196104335371079592829894275340198814042987619423735604589214953541031657856672619165651035742461582748660585252716371805589903412866775246486345106100220592162 (-1019380596999968243139/250000000000000000000:ℚ) true)

private def tree_adv350Common_316 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_316_0

private theorem support_adv350Common_316 : ∀ j, ((model_adv350Common_316.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_316_0_valid : leaf_adv350Common_316_0.Valid model_adv350Common_316 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_316) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_316_0 (by decide +kernel)

private theorem valid_adv350Common_316 : tree_adv350Common_316.Valid model_adv350Common_316 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_316_0_valid

theorem middlePrimal_replay_adv350Common_316 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_316.orders model_adv350Common_316.signs := by
    simpa only [model_adv350Common_316,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_316.orders model_adv350Common_316.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_316.orders model_adv350Common_316.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_316.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_316.extra.eval (chartPoint p X)≤model_adv350Common_316.extra.bound := by
    simp only [model_adv350Common_316,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_316.signs i (model_adv350Common_316.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_316 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_316,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_316 valid_adv350Common_316

private def model_adv350Common_317 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2232333772055321222358108153646488818612070748551788 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_317_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 856477933684330425582324693868469173233062479594682668985829205584188734456303223918449682658844742475992111151690428108433214179047139715028388351569907953866485866357017332315401280809928953758630899427434232706896696830481686562 (-555329405140709264559/125000000000000000000:ℚ) true)

private def tree_adv350Common_317 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_317_0

private theorem support_adv350Common_317 : ∀ j, ((model_adv350Common_317.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_317_0_valid : leaf_adv350Common_317_0.Valid model_adv350Common_317 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_317) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_317_0 (by decide +kernel)

private theorem valid_adv350Common_317 : tree_adv350Common_317.Valid model_adv350Common_317 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_317_0_valid

theorem middlePrimal_replay_adv350Common_317 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_317.orders model_adv350Common_317.signs := by
    simpa only [model_adv350Common_317,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_317.orders model_adv350Common_317.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_317.orders model_adv350Common_317.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_317.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_317.extra.eval (chartPoint p X)≤model_adv350Common_317.extra.bound := by
    simp only [model_adv350Common_317,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_317.signs i (model_adv350Common_317.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_317 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_317,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_317 valid_adv350Common_317

private def model_adv350Common_318 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15944967590564703977372268 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_318_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 13 39484821664071967238525277596239111498205219589882028775118124230198932866521219363578016832144096185553167553786777020821095201584830871812048955114859590111938251958911615085051876567523899798487040 (-2301981052919925633/500000000000000000:ℚ) true)

private def tree_adv350Common_318 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_318_0

private theorem support_adv350Common_318 : ∀ j, ((model_adv350Common_318.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_318_0_valid : leaf_adv350Common_318_0.Valid model_adv350Common_318 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_318) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_318_0 (by decide +kernel)

private theorem valid_adv350Common_318 : tree_adv350Common_318.Valid model_adv350Common_318 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_318_0_valid

theorem middlePrimal_replay_adv350Common_318 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_318.orders model_adv350Common_318.signs := by
    simpa only [model_adv350Common_318,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_318.orders model_adv350Common_318.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_318.orders model_adv350Common_318.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_318.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_318.extra.eval (chartPoint p X)≤model_adv350Common_318.extra.bound := by
    simp only [model_adv350Common_318,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_318.signs i (model_adv350Common_318.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_318 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_318,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_318 valid_adv350Common_318
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 25) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 25 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 25 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_294 p ha hb X h
  · exact middlePrimal_replay_adv350Common_295 p ha hb X h
  · exact middlePrimal_replay_adv350Common_296 p ha hb X h
  · exact middlePrimal_replay_adv350Common_297 p ha hb X h
  · exact middlePrimal_replay_adv350Common_298 p ha hb X h
  · exact middlePrimal_replay_adv350Common_299 p ha hb X h
  · exact middlePrimal_replay_adv350Common_300 p ha hb X h
  · exact middlePrimal_replay_adv350Common_301 p ha hb X h
  · exact middlePrimal_replay_adv350Common_302 p ha hb X h
  · exact middlePrimal_replay_adv350Common_303 p ha hb X h
  · exact middlePrimal_replay_adv350Common_304 p ha hb X h
  · exact middlePrimal_replay_adv350Common_305 p ha hb X h
  · exact middlePrimal_replay_adv350Common_306 p ha hb X h
  · exact middlePrimal_replay_adv350Common_307 p ha hb X h
  · exact middlePrimal_replay_adv350Common_308 p ha hb X h
  · exact middlePrimal_replay_adv350Common_309 p ha hb X h
  · exact middlePrimal_replay_adv350Common_310 p ha hb X h
  · exact middlePrimal_replay_adv350Common_311 p ha hb X h
  · exact middlePrimal_replay_adv350Common_312 p ha hb X h
  · exact middlePrimal_replay_adv350Common_313 p ha hb X h
  · exact middlePrimal_replay_adv350Common_314 p ha hb X h
  · exact middlePrimal_replay_adv350Common_315 p ha hb X h
  · exact middlePrimal_replay_adv350Common_316 p ha hb X h
  · exact middlePrimal_replay_adv350Common_317 p ha hb X h
  · exact middlePrimal_replay_adv350Common_318 p ha hb X h

#print axioms solution
