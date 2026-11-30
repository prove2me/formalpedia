-- Prove2me | solution 1 for Hlawka320.advB0Span5p58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:14:46.728485+00:00
-- url     : https://prove2.me/submissions/ab4a487e-03aa-499d-8f61-c83e15c959c5

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩

private def model_adv320B0Span5p58_0 : ChartReplay 64 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 11397553651181801980765726579275880132376665004906551116857478876062313119039980668603496476829326563280894722573735006711145703173988442535509466952067770818292618951548581646611216 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_0_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 3392674179330318150361975804358596919651467124738393565331894987722154262297273214567108763695314910713612013119923822369273593442307877071283594783499973803452728318632274159289744970382924871381115066068749383529613611588615339970569482429833264 (-488446347676810923/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_0 : ChartTree 7 0 :=
  .leaf leaf_adv320B0Span5p58_0_0

private theorem support_adv320B0Span5p58_0 : ∀ j, ((model_adv320B0Span5p58_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_0_0_valid : leaf_adv320B0Span5p58_0_0.Valid model_adv320B0Span5p58_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p58_0_0 (by decide +kernel)

private theorem valid_adv320B0Span5p58_0 : tree_adv320B0Span5p58_0.Valid model_adv320B0Span5p58_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p58_0_0_valid

theorem middlePrimal_replay_adv320B0Span5p58_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_0.orders model_adv320B0Span5p58_0.signs := by
    simpa only [model_adv320B0Span5p58_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_0.orders model_adv320B0Span5p58_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_0.orders model_adv320B0Span5p58_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p58_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_0.extra.bound := by
    simp only [model_adv320B0Span5p58_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_0.signs i (model_adv320B0Span5p58_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_0 valid_adv320B0Span5p58_0

private def model_adv320B0Span5p58_1 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1846104068646285893152572128516746592421924982414293672644649958907314829587125696892751383171137973222425272214293258360464005888 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_1_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3434384849644079830216528736572267369540634244354012095037358792627147423992252088265472752002708840108056947862017548328007095918169883387997574251070499608143131529675839583795655349283458030895935702218164129557499686670655312362101606292201515 (-1977805851913911271311/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_1 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p58_1_0

private theorem support_adv320B0Span5p58_1 : ∀ j, ((model_adv320B0Span5p58_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_1_0_valid : leaf_adv320B0Span5p58_1_0.Valid model_adv320B0Span5p58_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p58_1_0 (by decide +kernel)

private theorem valid_adv320B0Span5p58_1 : tree_adv320B0Span5p58_1.Valid model_adv320B0Span5p58_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p58_1_0_valid

theorem middlePrimal_replay_adv320B0Span5p58_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_1.orders model_adv320B0Span5p58_1.signs := by
    simpa only [model_adv320B0Span5p58_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_1.orders model_adv320B0Span5p58_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_1.orders model_adv320B0Span5p58_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p58_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_1.extra.bound := by
    simp only [model_adv320B0Span5p58_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_1.signs i (model_adv320B0Span5p58_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_1 valid_adv320B0Span5p58_1

private def model_adv320B0Span5p58_2 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1786855709633401567372288845638674474595590626989196 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_2_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 700551276607143568172242880082030245657144849158274776516642301386759524160582418530282992299350651078825133792927123936920024471989423968660401499602501319195774216970833739146066515868028174682657030891265966704891679558209011746 (-454228533797740971/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_2 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p58_2_0

private theorem support_adv320B0Span5p58_2 : ∀ j, ((model_adv320B0Span5p58_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_2_0_valid : leaf_adv320B0Span5p58_2_0.Valid model_adv320B0Span5p58_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p58_2_0 (by decide +kernel)

private theorem valid_adv320B0Span5p58_2 : tree_adv320B0Span5p58_2.Valid model_adv320B0Span5p58_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p58_2_0_valid

theorem middlePrimal_replay_adv320B0Span5p58_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_2.orders model_adv320B0Span5p58_2.signs := by
    simpa only [model_adv320B0Span5p58_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_2.orders model_adv320B0Span5p58_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_2.orders model_adv320B0Span5p58_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p58_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_2.extra.bound := by
    simp only [model_adv320B0Span5p58_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_2.signs i (model_adv320B0Span5p58_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_2 valid_adv320B0Span5p58_2

private def model_adv320B0Span5p58_3 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1856054809988413413574700641564429417334306973809640 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 659664670062078132800153327582357962307244322657320031901396911559087531803083887587372376069808613791075383362342698067828327018957307816018939427554138086770298871102387924215466683228558140642547925732395205034080178842512093218 (-1869950449272643990221/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_3 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p58_3_0

private theorem support_adv320B0Span5p58_3 : ∀ j, ((model_adv320B0Span5p58_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_3_0_valid : leaf_adv320B0Span5p58_3_0.Valid model_adv320B0Span5p58_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p58_3_0 (by decide +kernel)

private theorem valid_adv320B0Span5p58_3 : tree_adv320B0Span5p58_3.Valid model_adv320B0Span5p58_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p58_3_0_valid

theorem middlePrimal_replay_adv320B0Span5p58_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_3.orders model_adv320B0Span5p58_3.signs := by
    simpa only [model_adv320B0Span5p58_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_3.orders model_adv320B0Span5p58_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_3.orders model_adv320B0Span5p58_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p58_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_3.extra.bound := by
    simp only [model_adv320B0Span5p58_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_3.signs i (model_adv320B0Span5p58_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_3 valid_adv320B0Span5p58_3

private def model_adv320B0Span5p58_4 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 16410769785669706461158417 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_4_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 185479566821310038524397516156083850955402528615359161985942951481225481361083122387135972284431574210110008079388958454373640392315372516583293325295994352996368285812894657147322591947818237069619756608707652718593 (-474427209787607829/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_4 : ChartTree 1 0 :=
  .leaf leaf_adv320B0Span5p58_4_0

private theorem support_adv320B0Span5p58_4 : ∀ j, ((model_adv320B0Span5p58_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_4_0_valid : leaf_adv320B0Span5p58_4_0.Valid model_adv320B0Span5p58_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p58_4_0 (by decide +kernel)

private theorem valid_adv320B0Span5p58_4 : tree_adv320B0Span5p58_4.Valid model_adv320B0Span5p58_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p58_4_0_valid

theorem middlePrimal_replay_adv320B0Span5p58_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_4.orders model_adv320B0Span5p58_4.signs := by
    simpa only [model_adv320B0Span5p58_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_4.orders model_adv320B0Span5p58_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_4.orders model_adv320B0Span5p58_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p58_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_4.extra.bound := by
    simp only [model_adv320B0Span5p58_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_4.signs i (model_adv320B0Span5p58_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_4 valid_adv320B0Span5p58_4

private def model_adv320B0Span5p58_5 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 16410769785669706461158417 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_5_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 14 162470803902034908986819729329341431274574113583757354190901021406932566259745829715603157478823881556759447170813701158877137053703184733407196014633954279764572218276916777999891388955054883101367858620800147914786 (-474427205734566429/125000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_5 : ChartTree 1 0 :=
  .leaf leaf_adv320B0Span5p58_5_0

private theorem support_adv320B0Span5p58_5 : ∀ j, ((model_adv320B0Span5p58_5.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_5_0_valid : leaf_adv320B0Span5p58_5_0.Valid model_adv320B0Span5p58_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p58_5_0 (by decide +kernel)

private theorem valid_adv320B0Span5p58_5 : tree_adv320B0Span5p58_5.Valid model_adv320B0Span5p58_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p58_5_0_valid

theorem middlePrimal_replay_adv320B0Span5p58_5 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_5.orders model_adv320B0Span5p58_5.signs := by
    simpa only [model_adv320B0Span5p58_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_5.orders model_adv320B0Span5p58_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_5.orders model_adv320B0Span5p58_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_5.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p58_5.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_5.extra.bound := by
    simp only [model_adv320B0Span5p58_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_5.signs i (model_adv320B0Span5p58_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_5 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_5 valid_adv320B0Span5p58_5
private def cap_adv320B0Span5p58_6_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_0_valid : cap_adv320B0Span5p58_6_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_1_valid : cap_adv320B0Span5p58_6_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_1) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_2_valid : cap_adv320B0Span5p58_6_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_3_valid : cap_adv320B0Span5p58_6_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_4_valid : cap_adv320B0Span5p58_6_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_5_valid : cap_adv320B0Span5p58_6_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_6_valid : cap_adv320B0Span5p58_6_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_6) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_7_valid : cap_adv320B0Span5p58_6_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6309683571857/10000000000000:ℚ),(50330731/100000000:ℚ),(3207853/12500000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_8_valid : cap_adv320B0Span5p58_6_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_8) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_9 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_9_valid : cap_adv320B0Span5p58_6_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_9) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2600967425097/5000000000000:ℚ),(45381769/100000000:ℚ),(45381769/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_10_valid : cap_adv320B0Span5p58_6_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_10) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_11_valid : cap_adv320B0Span5p58_6_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_11) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_12 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(35100805953/40000000000:ℚ),(31057257/100000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_12_valid : cap_adv320B0Span5p58_6_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_12) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_13 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(5262677/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_13_valid : cap_adv320B0Span5p58_6_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_13) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_14 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8775201472417/10000000000000:ℚ),(31057257/100000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_14_valid : cap_adv320B0Span5p58_6_14.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_14) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_15 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(1172089/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_15_valid : cap_adv320B0Span5p58_6_15.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_15) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_16_valid : cap_adv320B0Span5p58_6_16.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_16) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_17_valid : cap_adv320B0Span5p58_6_17.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_17) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_18 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2136837773077/2500000000000:ℚ),(3856957/12500000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_18_valid : cap_adv320B0Span5p58_6_18.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_18) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_6_19 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6976833640209/10000000000000:ℚ),(13077109/25000000:ℚ),(1870653/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_6_19_valid : cap_adv320B0Span5p58_6_19.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_6_19) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p58_6 : ChartReplay 64 106 20 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 35072395882994066304013439548816677141184723311959885473040821743103432233710951493050478027797051144926629392752541530228100950460292034901874951015141415303702615405812988374194376162447659142653102436969822164007965738408565652819870902160290751055693527483237324547103381570867838770464156913907053301189560684994130618299255097649935128870071099413377833617334792104891549838895105962151280841554754185893543262518950741861423346004681789320710560128106063677456059619055991928337616204946976857807198644440451245284449294860619376439602544167231635666495264614768170450733956074511506735728870686033833564592248600798701029676545371667499365873759650389613198939838935839755600453294509002572411865516945073481491256091629486736515940620086901526086270476851932222657405415942153770946338249207374350483287601599218758590249824614256217798907652814247587064117353804518835239816330843127072723807092480349701495179540586887222517689582531191558768265889380821514498360146305068662841558805405372656387860085052630847795065863400220788432627668669813164645653155287978797783787477393641221762930937519847889494637645770861528978475500807156810952282711583379778016034239147623178077335847234892169134075910678039437157103275892766640538923165704199511389794230996911371552228356236295314897147922998557923836521570489190567259181060604335701041040208213681481407123773232082102173912878396756317748405765021204929783281407101086188682281956183331825894886572389729612234726104147768218221915731616150645926821952111880372516118137578548911968497483294543915819702777462329793808680991136370026831358091099644602686839236928343264213992158474732096657367452497780090971076264021771448453124368344006721387794146804138445802607801802144146119789541403942569486982881067285987962947632664963112935544990652191170148302970905108028558084536600458635979185519130634609021036749305567263088175499268876025462201981456609708172286305736482236769390719473420382538783315897892457952931773577582688652023406451479235488923814410019782465856668047945115042681248813144984902751332884510262458885683046016261950874838944800007634725078056561244921457887946520194323367425576006661998525167671475496665634403504388321710638082751568520191170278932445123340005296068870336128093734622007071305409897024410879613528846221321082325898366716056294462462291741863599779177940925923783909994951883043875745390285366235461530814857951141798593318152941639987998723483230123007897650157073675803335066484741858958354766767662469005132574486273780954629432602327074365929145225766880021084361050189202852526546884870109171222877239679090922116143112692759270034176142102454108956291697200587614542061595974652803965788211687141014615367566600659785843353902020 j.val
  caps := ![cap_adv320B0Span5p58_6_0,cap_adv320B0Span5p58_6_1,cap_adv320B0Span5p58_6_2,cap_adv320B0Span5p58_6_3,cap_adv320B0Span5p58_6_4,cap_adv320B0Span5p58_6_5,cap_adv320B0Span5p58_6_6,cap_adv320B0Span5p58_6_7,cap_adv320B0Span5p58_6_8,cap_adv320B0Span5p58_6_9,cap_adv320B0Span5p58_6_10,cap_adv320B0Span5p58_6_11,cap_adv320B0Span5p58_6_12,cap_adv320B0Span5p58_6_13,cap_adv320B0Span5p58_6_14,cap_adv320B0Span5p58_6_15,cap_adv320B0Span5p58_6_16,cap_adv320B0Span5p58_6_17,cap_adv320B0Span5p58_6_18,cap_adv320B0Span5p58_6_19]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_6_0 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2288706718017688042823083192836584734683857647517091191618640740473602144035676157610830525618649108045077979727482954534622976982765524246257686490452125015662091810289023892126313941595099460345862865253322789118222237624683411658807591589412993 (-496735124324097614847/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_1 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 3331970034561537685248341926320602512152878254967646387239245387831012405255237524356868319500288531164050204164075599151702098836541238643423080004386877999228041400841524496446271844720557662566614024825892882671982130553798536683858845479489665 (-966413943652698818223/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_2 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 3359993928031597874351108891857387888491931682742940762782941883546235074833188278308411678273310972992921381998378293037430810686645590090834805012998826873589498534842960857043795518292557417814942815731907728256395041559740612907346144938717313 (-967482677649689247/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_3 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2988397517369500365869992328154059381844383209762199426372902984674504703232422615738634200074064819838880433899851263045032351194337763764969526216817006026512167568508121378926917020078971063354694905777699338470864338862771419558819111321874561 (-964731116838507555711/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_4 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1715217338468766117355337838873732815339953463108726299065289526854667029479261145780226527360640437392245044636661474659017967923159497256340953451333955231809761008659946181096679363235975142032640438656698982779172879787037519866744689558331649 (-247443328914951950163/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_5 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2019856569639923777009722603185682646966381678183556773142371416490345001442590815136484847896321429796818816744476592315066924182923437135714135081171337871632328556761149324241350443123174481365690715781066421871003205552541564064406276900339969 (-980030698389903143001/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_6 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1758281355243088819345003693548680410610541384628952919378082410615417115982212278241760118919983343214336780684898608401135258093057815653698932221369974105661586399750119334482870952503124869986983659697294685844715400264667458799513285401235713 (-992469039427745646963/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_7 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2735724050146696932408383996505429749422237959653700207824960902696143507071720666893496833419133858485699751579653636234846805769027233914093368422444814698981770028519807912696363712610783739965225215075947150985881408992509709239144517068300417 (-1972505904855683307/500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_8 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2700430874879817206842049850270425100125913849705263568443355368948271200440206493918177869765502287921617409483074032984912875770039877604467465295342747049182620853356538678610799536606705405774631691025375553693973446219573571728922961903349889 (-61570859283455445339/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_9 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1657523541747116285328524400163169343280996733192256756478291684697446380708253421481720759445645800644980483444065653778557127218801605297726265149713617615178231254014925635027032200684324784622323233522766713347217437228620506211714717590749313 (-987370743902072725617/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_10 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1653695606570947518394694436656807522841402734176479872668078774298942445986665672778300341703346241421472287868568862907142955649892659328122067020781373368765129858939701189138852021714387673415708730598389181186636317164772382424268069250277505 (-24661749088377359667/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_11 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1312854240368596312867552098370177390767565585416533071445034560358538757239662521404986177419355875222370355371939525142122771725695731982275465743265611361639526889286170542225561101550188184201915042463363344549067182420555891483712391896354945 (-495492551756576226417/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_12 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1423565497986867353293139581846037418878873572240191597843787853685856886727949555828289004303074825284132931667793425753063042534824837935690148080504746741668163427891588493958123433468051100327775976142238095309065702573837385878350932319256705 (-1978807601598679414119/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_13 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1222419346716525547071474812074553376667639110734372189351772387962012234307461242805783375950697240512716341566486252688304526456549623188593393100510136546143763234634492880513576832432055240577663612362161686499943761022064890524720762159181953 (-985184962707371622693/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_14 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2318026290042237014414609305472369971931963146732319520685109864713469512790418757386867509540376726875803565460944857756542836593462481331856570205432935736429707322390343940051736970259880169559931410813885363068194627379757073444221757182230657 (-1983356938649521381911/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_15 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2794370226867267331077063126250746687184588735327836792464579015741874632982632526780651310101406073137279009283506488514499434755740196125597899819959392852904716353099268995144301841281104244301275805909223160574595620312288417796858377190797441 (-246383920006638687831/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_16 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1154955450222551062871306001253341343081759162308151896201495163518967361412289798769116890354979641332509518804351321496583500807413598418208954026879960467581116476583915482617382426921320536210617425407740801749260890045077241072354495021289729 (-988306105404123519801/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_17 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1885530564954540264806394741821539446421911081424764570690455133844208841196274208155189218605607069511062580566386682334426005355816201182342789802426429746339498354551195073714009484205154409879680664888015960320652402670117220359920800672972929 (-1980473645195808903/500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_18 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1991450723968130566201296484933102040915552138870288262943914974430736122927058142063023591211654738776308710640333574712542517708048084730235309784735192079551190736737708929178306277644724482370718218690726451815470251839274685265386853661761665 (-79199411532918945633/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_19 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1230766268205265683407692683781035054244311611194660187760921610759524325652123041398597027351614039110245034720227023389454964246115881551207583889867496349079649647538306349572304429321561287340959999762531036724159200004516910363903980934295681 (-1983145924068596088753/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_20 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 641675584215533016041127303363044095428498413360957631130061192018750311910318208956855401714375481077987180174464029198426607996501328552454802633636128505075697553222589376610403229056169636514911667983027834296859601898842018107365325088108813 (-1959835133078611621017/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_21 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1156130948235659007701683139666830406657301889352995022081751848436374379897829235153237199089762179941600680049257245580944310909824776774476149425245603242010793467283443069778139334930194369874558690589158557354476936430498937444897462959206669 (-248316397384896912123/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_22 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1679236914917465885897599336987344446251805271522033961378322041554695368532491570382000448811428986757300800530922245039552523691263107489301852118460266271531055898868072807328456441344142968977409589289700989733670432591941470161409424128528513 (-993310786889296511097/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_23 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1726687339123642839269524730840834734439870359127287879744646725249132364319996842394302122038751459759073315700531687432080883974119037623935243945874821014299257215226053237933287874301280488786803209125209768087766354788616112840827168361816193 (-7868526407910990069/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_24 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1572467547800144268922752625578657411558451882259206860568811904197484443649510336747117802776969858559580045389456353069450891336231042307988507596035554733782173402856532848212186244726715472170733277464316049319409322386989503914301051884957825 (-983343190498372527249/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_25 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1240598021064164620299205054503911501932659586494413619567652118827985630389415737286392570379231141934582936759013547008835117110971004911831945372262922746207843078287933394543414205418043707023928632341572660896289542698826827444326944454877446 (-248411896045849252893/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_26 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 881438264774260673287602938457543668326846075939094311556498303683487645397444948184364083954273651177535608519174314451089682602777992605786475972330562321974816491604076887423644826557887132011622624093816247473219120303797686643169003928649992 (-123534264057508930953/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_27 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1159473524892522515786166636088780709302865144185307961008943147290277583308067684482673444601668334404748816292005528389884950720558067549329698550081349993451873648310841185168517141293373647976675716921671659468892922558545490497492082824798337 (-1971089919648528707247/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_28 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1283255393145807189058073289160675093330054763415028823372305291491749640013353085045264923915254875260340590461205763852474154921095944656366791877009111789192688926724689832560301557316448653953552514149224253543600177015784415666650546910724358 (-243534594827787023547/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_29 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2484239156496554401963937548740387160509316016828722502468784101064776992476420959687049029278094040543681030444307403366995585016852324066340917131882433564843074420227097107042698994083564838394747804626504992824108781845385833286096966620856449 (-956726260062561579/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_30 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 649516882672354532525446063850961269009666479382092659939729409198430436504325406631596326062565087523966621967872676475061514445429861788835735738725207168810370829029131540093242281385384328029974931270561867447902447603845210648541787697783043 (-1970072013964108466409/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_31 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1931330134649952543073679458800477347589186753113952107942609842531893520584796802099788558607163760113842766251047107372597258850442614856431345065945207688561451058073934309223646389618205208446609856962831049335008836957555019653660515080712451 (-243592417580239722489/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_32 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 2089598192142150063281086176760651860491000546199873967097844261804371563398507007240822007392187921350698552205988703518393226973473331633340729556185156782037778067262828489500349039195793115961475431400159566332312467006180132722777582258143361 (-1941303029050534726431/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_33 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1277314322520767997714233987814085563066716661241818936147988744359517025194115445914800566018652182398220973494661660282869632037636722128699002346576693433321620574110931532132934655860562141607865433589560155776633828721033173286324502338748545 (-980119498203501401751/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_6_34 : ReplayLeaf 106 20 := (decodeReplayLeaf 16 1228196634237058166318655363595134986438532420782144074175615089204329134954829546890781155327686664667226065505560724265250412389306774240264766900695384832890448319477034453420457588919318161650376835051482645580394880329926095990256848579727489 (-988857032213433394443/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_6 : ChartTree 106 20 :=
  .split 2 false
    (.split 0 false
      (.split 1 false
        (.leaf leaf_adv320B0Span5p58_6_0)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p58_6_1)
          (.split 0 true
            (.leaf leaf_adv320B0Span5p58_6_2)
            (.leaf leaf_adv320B0Span5p58_6_3))))
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_6_4)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_6_5)
              (.leaf leaf_adv320B0Span5p58_6_6)))
          (.split 1 false
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_6_7)
              (.leaf leaf_adv320B0Span5p58_6_8))
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_6_9)
              (.split 0 false
                (.leaf leaf_adv320B0Span5p58_6_10)
                (.split 2 false
                  (.leaf leaf_adv320B0Span5p58_6_11)
                  (.split 0 true
                    (.leaf leaf_adv320B0Span5p58_6_12)
                    (.leaf leaf_adv320B0Span5p58_6_13)))))))
        (.leaf leaf_adv320B0Span5p58_6_14)))
    (.split 0 false
      (.leaf leaf_adv320B0Span5p58_6_15)
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_6_16)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_6_17)
              (.split 0 false
                (.leaf leaf_adv320B0Span5p58_6_18)
                (.split 2 true
                  (.split 2 false
                    (.leaf leaf_adv320B0Span5p58_6_19)
                    (.leaf leaf_adv320B0Span5p58_6_20))
                  (.leaf leaf_adv320B0Span5p58_6_21)))))
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_6_22)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_6_23)
              (.split 0 false
                (.leaf leaf_adv320B0Span5p58_6_24)
                (.split 2 true
                  (.leaf leaf_adv320B0Span5p58_6_25)
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_adv320B0Span5p58_6_26)
                      (.leaf leaf_adv320B0Span5p58_6_27))
                    (.leaf leaf_adv320B0Span5p58_6_28)))))))
        (.split 0 true
          (.leaf leaf_adv320B0Span5p58_6_29)
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_6_30)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_6_31)
              (.split 0 false
                (.leaf leaf_adv320B0Span5p58_6_32)
                (.split 0 true
                  (.leaf leaf_adv320B0Span5p58_6_33)
                  (.leaf leaf_adv320B0Span5p58_6_34))))))))

private theorem support_adv320B0Span5p58_6 : ∀ j, ((model_adv320B0Span5p58_6.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_6_0_valid : leaf_adv320B0Span5p58_6_0.Valid model_adv320B0Span5p58_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p58_6_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_1_valid : leaf_adv320B0Span5p58_6_1.Valid model_adv320B0Span5p58_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_6_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_2_valid : leaf_adv320B0Span5p58_6_2.Valid model_adv320B0Span5p58_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B0Span5p58_6_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_3_valid : leaf_adv320B0Span5p58_6_3.Valid model_adv320B0Span5p58_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p58_6_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_4_valid : leaf_adv320B0Span5p58_6_4.Valid model_adv320B0Span5p58_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p58_6_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_5_valid : leaf_adv320B0Span5p58_6_5.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_6_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_6_valid : leaf_adv320B0Span5p58_6_6.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span5p58_6_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_7_valid : leaf_adv320B0Span5p58_6_7.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_adv320B0Span5p58_6_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_8_valid : leaf_adv320B0Span5p58_6_8.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p58_6_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_9_valid : leaf_adv320B0Span5p58_6_9.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_6_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_10_valid : leaf_adv320B0Span5p58_6_10.Valid model_adv320B0Span5p58_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p58_6_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_11_valid : leaf_adv320B0Span5p58_6_11.Valid model_adv320B0Span5p58_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p58_6_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_12_valid : leaf_adv320B0Span5p58_6_12.Valid model_adv320B0Span5p58_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B0Span5p58_6_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_13_valid : leaf_adv320B0Span5p58_6_13.Valid model_adv320B0Span5p58_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span5p58_6_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_14_valid : leaf_adv320B0Span5p58_6_14.Valid model_adv320B0Span5p58_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p58_6_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_15_valid : leaf_adv320B0Span5p58_6_15.Valid model_adv320B0Span5p58_6 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false) leaf_adv320B0Span5p58_6_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_16_valid : leaf_adv320B0Span5p58_6_16.Valid model_adv320B0Span5p58_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span5p58_6_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_17_valid : leaf_adv320B0Span5p58_6_17.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_6_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_18_valid : leaf_adv320B0Span5p58_6_18.Valid model_adv320B0Span5p58_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p58_6_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_19_valid : leaf_adv320B0Span5p58_6_19.Valid model_adv320B0Span5p58_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p58_6_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_20_valid : leaf_adv320B0Span5p58_6_20.Valid model_adv320B0Span5p58_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span5p58_6_20 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_21_valid : leaf_adv320B0Span5p58_6_21.Valid model_adv320B0Span5p58_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p58_6_21 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_22_valid : leaf_adv320B0Span5p58_6_22.Valid model_adv320B0Span5p58_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p58_6_22 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_23_valid : leaf_adv320B0Span5p58_6_23.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_6_23 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_24_valid : leaf_adv320B0Span5p58_6_24.Valid model_adv320B0Span5p58_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p58_6_24 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_25_valid : leaf_adv320B0Span5p58_6_25.Valid model_adv320B0Span5p58_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_adv320B0Span5p58_6_25 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_26_valid : leaf_adv320B0Span5p58_6_26.Valid model_adv320B0Span5p58_6 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false).bisect 0 true false) leaf_adv320B0Span5p58_6_26 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_27_valid : leaf_adv320B0Span5p58_6_27.Valid model_adv320B0Span5p58_6 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span5p58_6_27 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_28_valid : leaf_adv320B0Span5p58_6_28.Valid model_adv320B0Span5p58_6 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true).bisect 2 false true) leaf_adv320B0Span5p58_6_28 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_29_valid : leaf_adv320B0Span5p58_6_29.Valid model_adv320B0Span5p58_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv320B0Span5p58_6_29 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_30_valid : leaf_adv320B0Span5p58_6_30.Valid model_adv320B0Span5p58_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_adv320B0Span5p58_6_30 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_31_valid : leaf_adv320B0Span5p58_6_31.Valid model_adv320B0Span5p58_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_6_31 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_32_valid : leaf_adv320B0Span5p58_6_32.Valid model_adv320B0Span5p58_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p58_6_32 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_33_valid : leaf_adv320B0Span5p58_6_33.Valid model_adv320B0Span5p58_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv320B0Span5p58_6_33 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_6_34_valid : leaf_adv320B0Span5p58_6_34.Valid model_adv320B0Span5p58_6 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_6) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv320B0Span5p58_6_34 (by decide +kernel)

private theorem valid_adv320B0Span5p58_6 : tree_adv320B0Span5p58_6.Valid model_adv320B0Span5p58_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p58_6_0_valid,⟨leaf_adv320B0Span5p58_6_1_valid,⟨leaf_adv320B0Span5p58_6_2_valid,leaf_adv320B0Span5p58_6_3_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p58_6_4_valid,⟨leaf_adv320B0Span5p58_6_5_valid,leaf_adv320B0Span5p58_6_6_valid⟩⟩,⟨⟨leaf_adv320B0Span5p58_6_7_valid,leaf_adv320B0Span5p58_6_8_valid⟩,⟨leaf_adv320B0Span5p58_6_9_valid,⟨leaf_adv320B0Span5p58_6_10_valid,⟨leaf_adv320B0Span5p58_6_11_valid,⟨leaf_adv320B0Span5p58_6_12_valid,leaf_adv320B0Span5p58_6_13_valid⟩⟩⟩⟩⟩⟩,leaf_adv320B0Span5p58_6_14_valid⟩⟩,⟨leaf_adv320B0Span5p58_6_15_valid,⟨⟨⟨leaf_adv320B0Span5p58_6_16_valid,⟨leaf_adv320B0Span5p58_6_17_valid,⟨leaf_adv320B0Span5p58_6_18_valid,⟨⟨leaf_adv320B0Span5p58_6_19_valid,leaf_adv320B0Span5p58_6_20_valid⟩,leaf_adv320B0Span5p58_6_21_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span5p58_6_22_valid,⟨leaf_adv320B0Span5p58_6_23_valid,⟨leaf_adv320B0Span5p58_6_24_valid,⟨leaf_adv320B0Span5p58_6_25_valid,⟨⟨leaf_adv320B0Span5p58_6_26_valid,leaf_adv320B0Span5p58_6_27_valid⟩,leaf_adv320B0Span5p58_6_28_valid⟩⟩⟩⟩⟩⟩,⟨leaf_adv320B0Span5p58_6_29_valid,⟨leaf_adv320B0Span5p58_6_30_valid,⟨leaf_adv320B0Span5p58_6_31_valid,⟨leaf_adv320B0Span5p58_6_32_valid,⟨leaf_adv320B0Span5p58_6_33_valid,leaf_adv320B0Span5p58_6_34_valid⟩⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p58_6 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_6.orders model_adv320B0Span5p58_6.signs := by
    simpa only [model_adv320B0Span5p58_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_6.orders model_adv320B0Span5p58_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_6.orders model_adv320B0Span5p58_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_6.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p58_6_0_valid
    · exact cap_adv320B0Span5p58_6_1_valid
    · exact cap_adv320B0Span5p58_6_2_valid
    · exact cap_adv320B0Span5p58_6_3_valid
    · exact cap_adv320B0Span5p58_6_4_valid
    · exact cap_adv320B0Span5p58_6_5_valid
    · exact cap_adv320B0Span5p58_6_6_valid
    · exact cap_adv320B0Span5p58_6_7_valid
    · exact cap_adv320B0Span5p58_6_8_valid
    · exact cap_adv320B0Span5p58_6_9_valid
    · exact cap_adv320B0Span5p58_6_10_valid
    · exact cap_adv320B0Span5p58_6_11_valid
    · exact cap_adv320B0Span5p58_6_12_valid
    · exact cap_adv320B0Span5p58_6_13_valid
    · exact cap_adv320B0Span5p58_6_14_valid
    · exact cap_adv320B0Span5p58_6_15_valid
    · exact cap_adv320B0Span5p58_6_16_valid
    · exact cap_adv320B0Span5p58_6_17_valid
    · exact cap_adv320B0Span5p58_6_18_valid
    · exact cap_adv320B0Span5p58_6_19_valid
  have hExtra : model_adv320B0Span5p58_6.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_6.extra.bound := by
    simp only [model_adv320B0Span5p58_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_6.signs i (model_adv320B0Span5p58_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_6 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_6 valid_adv320B0Span5p58_6
private def cap_adv320B0Span5p58_7_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_7_1_valid : cap_adv320B0Span5p58_7_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_7_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p58_7_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p58_7_12_valid : cap_adv320B0Span5p58_7_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p58_7_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p58_7 : ChartReplay 64 73 13 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 238651735941025760062288381001802462165474165125492175341324962126540840961001588512463674839874794116055606099023175732038638061480631536795464819795237792015406306870939014156422556224340072602106614315263638743657485896615351712350202286645411428863815947724383760854547838726912117179031931927715018860912938435991712623181666954456385756567460258540043547731853255147159025728858362616637228495876541503840011356258474967637387571782933067513081027555823528740724800919361365009354536466864644064890509946124872314358121051514927912317969386756887226243547936503641957743548528207620818035618938551773329998243617282268439075948304196572189106199447153944687760430494462840503361116713634795251254329840542314639886878299025097093318798677708396049612812005032749020291818083965511411975312192574737413585465066799255141253064837764883748746247832138799229278563347924878390354280892639569379467078761391342234008006952709864315543310616812756481969630431047980789670380084100361837457428327606385672720296186385163535138595972002694134908744205553852921870003227919767039678546827679104335058863351571415803594163120899769346609450478467442012831447486901317938940490377128613134873751312481948508148077317391701998916495267356492590987257572268614636589919637151729474434615425539724211261292164561300077795579724427807420772171164577253837900861948075446962140992610946810965514732029935942119019914484701546671615000453939147094568498321382579169038585422886136891802192580311707829150554592774719620816840501223562333909339380984347297344192456619114678980693514396535548203532677053171124892325533758954218074416918314152899778490495688321735154634076297424089176780934044935746229811653288407498472253786055217682792669348699593793401776076435040684792955637641624844157668923117385195351970098771628190893463922264078906023074768211636931864394369494973964213114042544181152037 j.val
  caps := ![cap_adv320B0Span5p58_6_2,cap_adv320B0Span5p58_7_1,cap_adv320B0Span5p58_6_1,cap_adv320B0Span5p58_6_0,cap_adv320B0Span5p58_6_5,cap_adv320B0Span5p58_6_6,cap_adv320B0Span5p58_6_14,cap_adv320B0Span5p58_6_17,cap_adv320B0Span5p58_6_15,cap_adv320B0Span5p58_6_3,cap_adv320B0Span5p58_6_16,cap_adv320B0Span5p58_6_4,cap_adv320B0Span5p58_7_12]
  extra := asRow 0 0

private def leaf_adv320B0Span5p58_7_0 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 2429649633056586832717580778716697404524546115506225715132771315522100326509129413568781310426559476050242319891140622926815459539062692501155800061017356548359976724262669602091655010390179257060135197549443658143943247817654044555936609203093633 (-4966288339112979057/1250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_1 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1518161779630613578215833333236456014036309264086453917089697618006189545418800199263742706576487540581558348898609596368910773497380452818190351013001682894015485261261883670466876034262731279455116935386571076815067259438995021868022605504864514 (-989091543196520034519/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_2 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 2188777170892618235975702182874467535303712755645895940632650353951599205980494737357444569800736768211000058824763115035244181385711771871241065281968836462073777857610782956672712039000266928103160592163235379747559159789741441534468265611473154 (-245513234335046394171/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_3 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1675751470841991623768872626672093092607172170244647782033931181240261466950991982504121028008850311783281051584605434937445806300115733947725879379481631389085295712099405559391699848368783746342042060887439042670842704939378310900481042020196610 (-988527421621654667157/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_4 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1855326256811859260376720300301342390288320339555445335943402665705368131711909532805078441867087586810430352958412025609959075586534962649953011797074890465748995277278979979142373406037664870659322611648100772589433315648214670984239696849277186 (-993415278011491037973/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_5 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1304976788771021602369049390973614712455619452738415210587290362278312118339938475135741723537118639360685221335626498953668142521718145843233126943538826878216237264560660504108679489580058253021653935147245774226258080038476577069936729498501249 (-246451302570114325719/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_6 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1922473500761067122257351083855947206035803535111893883367785202097700981792948507935171666307840872082007595992687510487965537753052627017971683352383777420047384314283492371664882473999089304775241504591350825266289497760602006935998190646268033 (-7864159419141291801/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_7 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 2045660639430188525341253800330618445303680100570540876985316440702601575954812420186771601382989596777916492847455750811422765488924113020366398391450608920718398135757540601427562150972937274163873029317478809450242700939783853568537091423137921 (-491554299192768893553/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_8 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1222226599424325673597178786960237724447624981524380344062785656141648186979494287712012750998716524634534873182825339952637016169338918035413402485112180786765789788778836241033683515587572658947465936738512603347515718676846170529915559123591432 (-992095905139672849089/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_9 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1056479686525437046496924704389658720863264426894037881473744142793799643389254687679112995870722171679357989552795610174357765436710618026676493344598573358768384342103291311962317121595378532113939570085746018257617626010099912889552773304807554 (-397811067715689262263/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_10 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 971205158824199954961825805888444248940580738607257766226618413029384580234316333075038963401613681039062759284309825381825224150939616731943191906390120636364419678915956514084664958801169990466101063521435694829366343701046658052824126514016386 (-994229449981036127733/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_11 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1883014066726343514542966099736154892782943028482889034436271461226507793813458704386754999152408698034546144081755627987742829858537067527547585772023961981987631347121955106976402216591785154825168497611991323940549614481233791983436733836677249 (-491185250133180893631/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_12 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 2033690225129668643438810254843510540911508952599868619491436564066849769253141684782148666505078811924938781714173962956799929663621620002458007354388389748364371829341224886208356699956784734058634604185891651804767599585241896629392782535368969 (-981254796904178799579/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_13 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1672329685466806538644306628987232294522367484825390263188262158355037133077573671089309144570287323053472974526228555437937167099343145986978675560859680287451951032160354429996487406121296866987345406629175147418782115788966842097146702271586569 (-243714537509745429879/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_14 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1275614213262766333761623982569270131681910457545397735728691816359534055541523167478857703646486231965164480179835484335578546601652859392915190901857391500885258309161317332685892604645280766849182669674673909328451302220327945564309496078864649 (-396220497153655594227/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_15 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 2104241412306067515394728702894980341410573619884707288465661265616379841451281373411542956288725270499114985370353948433831743959108692924938943111082084234534030503413380405622116336110266337796268353301966463879457428549310195193497212253724802 (-970592690467766826543/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_16 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 2236158700965299073426318393702002128140231212457159916099672094875949900434139076405147858006686876035411054729415619738735126144355690623774912415280683735682453906512891337684452597148482460110353406528411543453442402798120447966366927407349889 (-980885044589578298637/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_17 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 3343652083284765715429817891488648177870520138537724485087748187312466701704720856043515757533660377324870305434916247281112185681288311670506470934665972531702422059147548822871604488435650875742722647282333758808568221817523388364545907617276034 (-9627772002741129/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_18 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1527352673789878061989923253222852135104296027708345605961737736699700878438033467941398097644733473326720492017152139911191553845104610750617230942414647027687225497227921930038199784013435427809142973389632726456104830792886376726610533649997954 (-969544851622435236843/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_19 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 1602392059805958383360203490714939721248439539791830209702659368729834798727372770316240171842752341815776093843645520059361393387966053047029811036583924362840301171254297806398192573946990266971524558540539105946654733738685037765723872674201730 (-15149536453470625797/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span5p58_7_20 : ReplayLeaf 73 13 := (decodeReplayLeaf 16 3261305334858190759799275578188210928284022665466392689730179786892761851925279888789958148198878331261920005588163783458979041891572674661897452780777046881408669566028882041873134178100981981660461737055890824186595793738117873817714585667657858 (-11738326391759588313/3125000000000000000:ℚ) true)

private def tree_adv320B0Span5p58_7 : ChartTree 73 13 :=
  .split 2 true
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B0Span5p58_7_0)
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_7_1)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_7_2)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p58_7_3)
                (.leaf leaf_adv320B0Span5p58_7_4))))
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_7_5)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_7_6)
              (.split 2 true
                (.split 0 true
                  (.split 0 false
                    (.leaf leaf_adv320B0Span5p58_7_7)
                    (.leaf leaf_adv320B0Span5p58_7_8))
                  (.leaf leaf_adv320B0Span5p58_7_9))
                (.leaf leaf_adv320B0Span5p58_7_10))))))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p58_7_11)
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv320B0Span5p58_7_12)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p58_7_13)
              (.leaf leaf_adv320B0Span5p58_7_14)))
          (.leaf leaf_adv320B0Span5p58_7_15))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv320B0Span5p58_7_16)
        (.split 1 false
          (.leaf leaf_adv320B0Span5p58_7_17)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p58_7_18)
            (.leaf leaf_adv320B0Span5p58_7_19))))
      (.leaf leaf_adv320B0Span5p58_7_20))

private theorem support_adv320B0Span5p58_7 : ∀ j, ((model_adv320B0Span5p58_7.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p58_7_0_valid : leaf_adv320B0Span5p58_7_0.Valid model_adv320B0Span5p58_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p58_7_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_1_valid : leaf_adv320B0Span5p58_7_1.Valid model_adv320B0Span5p58_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span5p58_7_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_2_valid : leaf_adv320B0Span5p58_7_2.Valid model_adv320B0Span5p58_7 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_7_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_3_valid : leaf_adv320B0Span5p58_7_3.Valid model_adv320B0Span5p58_7 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p58_7_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_4_valid : leaf_adv320B0Span5p58_7_4.Valid model_adv320B0Span5p58_7 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 1 false true) leaf_adv320B0Span5p58_7_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_5_valid : leaf_adv320B0Span5p58_7_5.Valid model_adv320B0Span5p58_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p58_7_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_6_valid : leaf_adv320B0Span5p58_7_6.Valid model_adv320B0Span5p58_7 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_7_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_7_valid : leaf_adv320B0Span5p58_7_7.Valid model_adv320B0Span5p58_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p58_7_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_8_valid : leaf_adv320B0Span5p58_7_8.Valid model_adv320B0Span5p58_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p58_7_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_9_valid : leaf_adv320B0Span5p58_7_9.Valid model_adv320B0Span5p58_7 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span5p58_7_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_10_valid : leaf_adv320B0Span5p58_7_10.Valid model_adv320B0Span5p58_7 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p58_7_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_11_valid : leaf_adv320B0Span5p58_7_11.Valid model_adv320B0Span5p58_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p58_7_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_12_valid : leaf_adv320B0Span5p58_7_12.Valid model_adv320B0Span5p58_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_adv320B0Span5p58_7_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_13_valid : leaf_adv320B0Span5p58_7_13.Valid model_adv320B0Span5p58_7 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p58_7_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_14_valid : leaf_adv320B0Span5p58_7_14.Valid model_adv320B0Span5p58_7 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span5p58_7_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_15_valid : leaf_adv320B0Span5p58_7_15.Valid model_adv320B0Span5p58_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv320B0Span5p58_7_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_16_valid : leaf_adv320B0Span5p58_7_16.Valid model_adv320B0Span5p58_7 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p58_7_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_17_valid : leaf_adv320B0Span5p58_7_17.Valid model_adv320B0Span5p58_7 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv320B0Span5p58_7_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_18_valid : leaf_adv320B0Span5p58_7_18.Valid model_adv320B0Span5p58_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p58_7_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_19_valid : leaf_adv320B0Span5p58_7_19.Valid model_adv320B0Span5p58_7 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p58_7_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p58_7_20_valid : leaf_adv320B0Span5p58_7_20.Valid model_adv320B0Span5p58_7 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p58_7) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) leaf_adv320B0Span5p58_7_20 (by decide +kernel)

private theorem valid_adv320B0Span5p58_7 : tree_adv320B0Span5p58_7.Valid model_adv320B0Span5p58_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span5p58_7_0_valid,⟨⟨leaf_adv320B0Span5p58_7_1_valid,⟨leaf_adv320B0Span5p58_7_2_valid,⟨leaf_adv320B0Span5p58_7_3_valid,leaf_adv320B0Span5p58_7_4_valid⟩⟩⟩,⟨leaf_adv320B0Span5p58_7_5_valid,⟨leaf_adv320B0Span5p58_7_6_valid,⟨⟨⟨leaf_adv320B0Span5p58_7_7_valid,leaf_adv320B0Span5p58_7_8_valid⟩,leaf_adv320B0Span5p58_7_9_valid⟩,leaf_adv320B0Span5p58_7_10_valid⟩⟩⟩⟩⟩,⟨leaf_adv320B0Span5p58_7_11_valid,⟨⟨leaf_adv320B0Span5p58_7_12_valid,⟨leaf_adv320B0Span5p58_7_13_valid,leaf_adv320B0Span5p58_7_14_valid⟩⟩,leaf_adv320B0Span5p58_7_15_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p58_7_16_valid,⟨leaf_adv320B0Span5p58_7_17_valid,⟨leaf_adv320B0Span5p58_7_18_valid,leaf_adv320B0Span5p58_7_19_valid⟩⟩⟩,leaf_adv320B0Span5p58_7_20_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p58_7 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p58_7.orders model_adv320B0Span5p58_7.signs := by
    simpa only [model_adv320B0Span5p58_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p58_7.orders model_adv320B0Span5p58_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p58_7.orders model_adv320B0Span5p58_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p58_7.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p58_6_2_valid
    · exact cap_adv320B0Span5p58_7_1_valid
    · exact cap_adv320B0Span5p58_6_1_valid
    · exact cap_adv320B0Span5p58_6_0_valid
    · exact cap_adv320B0Span5p58_6_5_valid
    · exact cap_adv320B0Span5p58_6_6_valid
    · exact cap_adv320B0Span5p58_6_14_valid
    · exact cap_adv320B0Span5p58_6_17_valid
    · exact cap_adv320B0Span5p58_6_15_valid
    · exact cap_adv320B0Span5p58_6_3_valid
    · exact cap_adv320B0Span5p58_6_16_valid
    · exact cap_adv320B0Span5p58_6_4_valid
    · exact cap_adv320B0Span5p58_7_12_valid
  have hExtra : model_adv320B0Span5p58_7.extra.eval (chartPoint p X)≤model_adv320B0Span5p58_7.extra.bound := by
    simp only [model_adv320B0Span5p58_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p58_7.signs i (model_adv320B0Span5p58_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p58_7 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p58_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p58_7 valid_adv320B0Span5p58_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![true,true,false]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![true,false,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![true,false,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p58_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_4 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_5 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_6 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p58_7 p ha hb X h

#print axioms solution
