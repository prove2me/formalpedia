-- Prove2me | solution 1 for Hlawka320.advB0Span5p34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:13:41.112187+00:00
-- url     : https://prove2.me/submissions/0463dc31-e243-4cc8-a6a8-3da23c076924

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

private def model_adv320B0Span5p34_0 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p34_0_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 124296870125601478877738378252092363643473979147826182458276584944429433187734922592507833670584808329251585730198610522248962383931942497326437397213692329036943406060875157744837899819508729487763455384549101817857 (-913020026785475678987/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p34_0 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p34_0_0

private theorem support_adv320B0Span5p34_0 : ∀ j, ((model_adv320B0Span5p34_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p34_0_0_valid : leaf_adv320B0Span5p34_0_0.Valid model_adv320B0Span5p34_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p34_0_0 (by decide +kernel)

private theorem valid_adv320B0Span5p34_0 : tree_adv320B0Span5p34_0.Valid model_adv320B0Span5p34_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p34_0_0_valid

theorem middlePrimal_replay_adv320B0Span5p34_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p34_0.orders model_adv320B0Span5p34_0.signs := by
    simpa only [model_adv320B0Span5p34_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p34_0.orders model_adv320B0Span5p34_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p34_0.orders model_adv320B0Span5p34_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p34_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p34_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p34_0.extra.bound := by
    simp only [model_adv320B0Span5p34_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p34_0.signs i (model_adv320B0Span5p34_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p34_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p34_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p34_0 valid_adv320B0Span5p34_0

private def model_adv320B0Span5p34_1 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p34_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 124296870125601478877738378252092363643473979147826182458276584944429433187734922592507833670584808329251585730198610522248962383931942497326437397213692329036943406060875157744837899819508729487763455384549101817857 (-913020026785475678987/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p34_1 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p34_1_0

private theorem support_adv320B0Span5p34_1 : ∀ j, ((model_adv320B0Span5p34_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p34_1_0_valid : leaf_adv320B0Span5p34_1_0.Valid model_adv320B0Span5p34_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p34_1_0 (by decide +kernel)

private theorem valid_adv320B0Span5p34_1 : tree_adv320B0Span5p34_1.Valid model_adv320B0Span5p34_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p34_1_0_valid

theorem middlePrimal_replay_adv320B0Span5p34_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p34_1.orders model_adv320B0Span5p34_1.signs := by
    simpa only [model_adv320B0Span5p34_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p34_1.orders model_adv320B0Span5p34_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p34_1.orders model_adv320B0Span5p34_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p34_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p34_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p34_1.extra.bound := by
    simp only [model_adv320B0Span5p34_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p34_1.signs i (model_adv320B0Span5p34_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p34_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p34_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p34_1 valid_adv320B0Span5p34_1
private def cap_adv320B0Span5p34_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_0_valid : cap_adv320B0Span5p34_2_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_1_valid : cap_adv320B0Span5p34_2_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_2_valid : cap_adv320B0Span5p34_2_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_3_valid : cap_adv320B0Span5p34_2_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_4 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_4_valid : cap_adv320B0Span5p34_2_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_5 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_5_valid : cap_adv320B0Span5p34_2_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_5) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_6_valid : cap_adv320B0Span5p34_2_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_7_valid : cap_adv320B0Span5p34_2_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_7) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_8_valid : cap_adv320B0Span5p34_2_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_9_valid : cap_adv320B0Span5p34_2_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_9) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p34_2_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p34_2_10_valid : cap_adv320B0Span5p34_2_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p34_2_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p34_2 : ChartReplay 64 81 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 700846973394407157614148248849533580539633008828977477512099850253731034062890348949894597739840343158787502332535047796060347584850460384226277101549303441053434426490496346956686056554543498209522959415901939995785967840743393742739278451153914724471727603986772858215343066335225682595529325018914405415965041090264072836390597815809343128464258622987299718261278294117736334851869782912688351726555213150003220407266184670324995397938888415365495902860320354199162191632137488881384671989199783850230543530187592960547263919266478791940644072217839499721390104670363574534048968136119690892816269439447348185895301833153952954093916065479143404929656612840544799322780017429833026177230605083434821675503719918765654536223810720137436385240655062879319318816249357786249753178181770606294408061615730026942361050593307673788254624121518322289295942730918351286158637076940546647371454028033695497911107972698339334202713077944230627002689817913273004438684973378175144309726546114028267114111550243844868008581686017545301422277276362258750548213630751172159090402062514152311267475380037759372111005912477958177708579986672019449823429410131057489974364022806056458205356817799542687339786283671325752695202856326822400922135234970235555932408759767817317977950551061681002253792217603280345822208678909412416298340402267779256080474768861205571638549690228834533337242120957014870630646563871750099691614749405741278395643286140099234615379538696420511879583585310171129988190849145413789741639227275717699201600156007020400220509388967893592052011441024650130717550617115892183438637334499131881220588319446682222705318024371442564181815342069923036052380846298538678565381729924786198925541583987739530176527556039832083285282432068202853111668693916008623507200108055583590498835134934966288739627132779194097067866121498053646539528567659415179706394014781011847214707404227969138860366626132468724754685359818127849630916325027102379865530589722751415093793402431327148385101277377451616024171057229761346881616453451459726090585064830773027692756302195289683638456480412685643034308100 j.val
  caps := ![cap_adv320B0Span5p34_2_0,cap_adv320B0Span5p34_2_1,cap_adv320B0Span5p34_2_2,cap_adv320B0Span5p34_2_3,cap_adv320B0Span5p34_2_4,cap_adv320B0Span5p34_2_5,cap_adv320B0Span5p34_2_6,cap_adv320B0Span5p34_2_7,cap_adv320B0Span5p34_2_8,cap_adv320B0Span5p34_2_9,cap_adv320B0Span5p34_2_10]
  extra := asRow 0 0

private def leaf_adv320B0Span5p34_2_0 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2673989619007241510436238347161774703400228004262182639049099992871175121541844100396873035672964977200063349036474148721833476659558864429513110085102404420327693863900702591391554573927402836154520298294613969901891139690562334933202922370691201 (-194259583226617112901/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_1 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1516826405552704153727724332677456641676312903970028582710059397917532752411077024519815433429279423218665138409740151155761566197959361734856633216015324663820079464149561870239395862149290639118556298543636124299116385435862481180307335892017410 (-986824436517703791897/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_2 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1975300636730106907009977418868660379714186218655674620099022797513277282629179848140203457735074737147305249225690587062728644377753844180272921062583409639368300061175190383987731277699050936600794368244547437623620404389638708119192199008526592 (-99335542204956599931/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_3 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1221105799967111077266198757926435028866738248024045482265068342371207118540629168242731621155103661225857518752685824323741257532240393746074879662969559038749966037000014360037154909017851693692430656284188465969306847012523084474505825044361474 (-395875803569251413/100000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_4 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1625625818407798129988073956026363784664455816483842247994144258268473674646829920514095405910517557854936113758315004187600480618263390253593427986928536554672775632352033980897885045193010966124175830092732051471175716394696369597092660176912642 (-987316125588259290141/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_5 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1420685176221177462117423415174981822089293905228559883074561111582052980406866317543508070552296404642882033875041485642610468901154221102063806664716802319022542631671110364486231815146486620594803550604406609079216905865279311653243310864572674 (-98980456798111815591/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_6 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1269643683558338410209793152223534899757612143651894691995428114424180071749123311549191802355703988385185492420085778008478610068590537565128682003716860388683993968442177029885150544513050841685914484121618611977951436696381668669659089964351618 (-494559079958072232963/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_7 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1434462882902321270923937124794524723467370888772999794136694301874110035130550493646283983989949258887631944655381562296448266023637680532415680538429974760352196456007796872465996057903211014539590023021614603378907497466518977432503762400419970 (-987412861106357567421/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_8 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2727991497628380760187618294567110875442588159954239277434331699581636090407558382184703475304578874280532576009514921638998045050959581626066591771022269906087213939424702927714926138493062719151817968950423830291552958269079371502194502286360705 (-239689631466722976501/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_9 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2140135125622809084547171461877626171495459459371686921751512748363665600065417480242268768272873614434779158596435923500342687333003315780078535750425315377777528338627516543359467433210775321117041162441835291308162014177780952195164278648144137 (-979674092993700099909/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_10 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2020932255811990376956502466747802041316222130061020322229869367906264179544403642822391907833163087905877352700310362737345421783330224180417498469259531002930358805774720229913959678072798808712733390571846172232291911680149026652641045192368258 (-7879194276429295107/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_11 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1619009507133704318966938668727526898563397336402825564704174312108389011269731128633499100141296005353994932832402443149691604004307534790073145600488346569877461646162353036406434101980662834538902043543161800288706184079244931221810558632653065 (-491278147687666634877/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_12 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1160224015126329537961146970169804304377239446288919039949718130904423398845320283221208205509639202287608139328468035478961934206191629953859786916905384189688432346834508891021678009667275240973416022681147064161506209873460532336738059324260617 (-247823191247029952463/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_13 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2980338492613285743940291074930205076238753197099395984863459051800652803380719635229722316239409178523371209294333360270931265764701434246241895272671635995391241045669263832102254369735344034730297891893814259574767427245399834923467663654412418 (-214541006179975061649/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_14 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2671779745255232831179720570988680026292023201080138973957940579370838758601758236813816048185326646836437915408629534433201885810661503100446381698968983114741648914329415778121830238917698187968835433780376829251494428383030419310974645719187585 (-482010344723917938801/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_15 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2452457159673350597546545211920257315935235433556761462245706406102833284466025993805741887111818193133733949646595517460191000926300695551750239359164135802550198340611131637590750428887096118485295652986246050553324046808545302961535877302644866 (-244122700160343958443/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_16 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1890617921356718966361583748458331214421172059164505874601693252021826491471381396968846090885170284263017458437640192830450526136426071227872756258394639273059400519867288547618518081606767450494848490932185127593925216362709427872498701554749570 (-618691866185601/156250000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_17 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 3312112166641793044148483676294586904649771582142909860347501142508533138761958855818463604625487814619612062303431711904546205033434681218368677718022080367146583340622651047501132166658552017118677827412430188603101847938977296151767149295657090 (-1907391075232693131/500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_18 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 1342171259793870307551977880216591540323465346546631236697467267059962845661513291035855559392485466929810694696109223827158482114294494806397415128843749235089872669414180582519686967999881364795840153580589318284220671987527230724984692428763266 (-989169716142625609149/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_19 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2039647132288985944690059814641811779978027855679197974390756325254010829340734304232462901462068222209889401190945857302632026746115513137784142411705588122405072006395318753831605079025633016024743287099564027157219201197338564331411742698119298 (-59773942635094283601/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p34_2_20 : ReplayLeaf 81 11 := (decodeReplayLeaf 16 2541338405962559635745472091324690128439741164054674112770812184029156790194460023599712800134335084613905005272293804712373631478039797477499407679619085985935233671649501301992917941004941552926690040667505976018411622937522912525983896281718914 (-959010808429057753407/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p34_2 : ChartTree 81 11 :=
  .split 2 false
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv320B0Span5p34_2_0)
            (.leaf leaf_adv320B0Span5p34_2_1))
          (.split 0 false
            (.leaf leaf_adv320B0Span5p34_2_2)
            (.split 1 true
              (.leaf leaf_adv320B0Span5p34_2_3)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p34_2_4)
                (.split 2 false
                  (.leaf leaf_adv320B0Span5p34_2_5)
                  (.leaf leaf_adv320B0Span5p34_2_6))))))
        (.leaf leaf_adv320B0Span5p34_2_7))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p34_2_8)
          (.leaf leaf_adv320B0Span5p34_2_9))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p34_2_10)
          (.split 1 true
            (.leaf leaf_adv320B0Span5p34_2_11)
            (.split 2 true
              (.leaf leaf_adv320B0Span5p34_2_12)
              (.leaf leaf_adv320B0Span5p34_2_13))))))
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p34_2_14)
          (.leaf leaf_adv320B0Span5p34_2_15))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p34_2_16)
          (.split 1 true
            (.leaf leaf_adv320B0Span5p34_2_17)
            (.split 2 true
              (.leaf leaf_adv320B0Span5p34_2_18)
              (.leaf leaf_adv320B0Span5p34_2_19)))))
      (.leaf leaf_adv320B0Span5p34_2_20))

private theorem support_adv320B0Span5p34_2 : ∀ j, ((model_adv320B0Span5p34_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p34_2_0_valid : leaf_adv320B0Span5p34_2_0.Valid model_adv320B0Span5p34_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p34_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_1_valid : leaf_adv320B0Span5p34_2_1.Valid model_adv320B0Span5p34_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p34_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_2_valid : leaf_adv320B0Span5p34_2_2.Valid model_adv320B0Span5p34_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p34_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_3_valid : leaf_adv320B0Span5p34_2_3.Valid model_adv320B0Span5p34_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p34_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_4_valid : leaf_adv320B0Span5p34_2_4.Valid model_adv320B0Span5p34_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p34_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_5_valid : leaf_adv320B0Span5p34_2_5.Valid model_adv320B0Span5p34_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p34_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_6_valid : leaf_adv320B0Span5p34_2_6.Valid model_adv320B0Span5p34_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p34_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_7_valid : leaf_adv320B0Span5p34_2_7.Valid model_adv320B0Span5p34_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B0Span5p34_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_8_valid : leaf_adv320B0Span5p34_2_8.Valid model_adv320B0Span5p34_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p34_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_9_valid : leaf_adv320B0Span5p34_2_9.Valid model_adv320B0Span5p34_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p34_2_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_10_valid : leaf_adv320B0Span5p34_2_10.Valid model_adv320B0Span5p34_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p34_2_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_11_valid : leaf_adv320B0Span5p34_2_11.Valid model_adv320B0Span5p34_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p34_2_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_12_valid : leaf_adv320B0Span5p34_2_12.Valid model_adv320B0Span5p34_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span5p34_2_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_13_valid : leaf_adv320B0Span5p34_2_13.Valid model_adv320B0Span5p34_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p34_2_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_14_valid : leaf_adv320B0Span5p34_2_14.Valid model_adv320B0Span5p34_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p34_2_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_15_valid : leaf_adv320B0Span5p34_2_15.Valid model_adv320B0Span5p34_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p34_2_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_16_valid : leaf_adv320B0Span5p34_2_16.Valid model_adv320B0Span5p34_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p34_2_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_17_valid : leaf_adv320B0Span5p34_2_17.Valid model_adv320B0Span5p34_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p34_2_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_18_valid : leaf_adv320B0Span5p34_2_18.Valid model_adv320B0Span5p34_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span5p34_2_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_19_valid : leaf_adv320B0Span5p34_2_19.Valid model_adv320B0Span5p34_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p34_2_19 (by decide +kernel)
private theorem leaf_adv320B0Span5p34_2_20_valid : leaf_adv320B0Span5p34_2_20.Valid model_adv320B0Span5p34_2 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p34_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span5p34_2_20 (by decide +kernel)

private theorem valid_adv320B0Span5p34_2 : tree_adv320B0Span5p34_2.Valid model_adv320B0Span5p34_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p34_2_0_valid,leaf_adv320B0Span5p34_2_1_valid⟩,⟨leaf_adv320B0Span5p34_2_2_valid,⟨leaf_adv320B0Span5p34_2_3_valid,⟨leaf_adv320B0Span5p34_2_4_valid,⟨leaf_adv320B0Span5p34_2_5_valid,leaf_adv320B0Span5p34_2_6_valid⟩⟩⟩⟩⟩,leaf_adv320B0Span5p34_2_7_valid⟩,⟨⟨leaf_adv320B0Span5p34_2_8_valid,leaf_adv320B0Span5p34_2_9_valid⟩,⟨leaf_adv320B0Span5p34_2_10_valid,⟨leaf_adv320B0Span5p34_2_11_valid,⟨leaf_adv320B0Span5p34_2_12_valid,leaf_adv320B0Span5p34_2_13_valid⟩⟩⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span5p34_2_14_valid,leaf_adv320B0Span5p34_2_15_valid⟩,⟨leaf_adv320B0Span5p34_2_16_valid,⟨leaf_adv320B0Span5p34_2_17_valid,⟨leaf_adv320B0Span5p34_2_18_valid,leaf_adv320B0Span5p34_2_19_valid⟩⟩⟩⟩,leaf_adv320B0Span5p34_2_20_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p34_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p34_2.orders model_adv320B0Span5p34_2.signs := by
    simpa only [model_adv320B0Span5p34_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p34_2.orders model_adv320B0Span5p34_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p34_2.orders model_adv320B0Span5p34_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p34_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p34_2_0_valid
    · exact cap_adv320B0Span5p34_2_1_valid
    · exact cap_adv320B0Span5p34_2_2_valid
    · exact cap_adv320B0Span5p34_2_3_valid
    · exact cap_adv320B0Span5p34_2_4_valid
    · exact cap_adv320B0Span5p34_2_5_valid
    · exact cap_adv320B0Span5p34_2_6_valid
    · exact cap_adv320B0Span5p34_2_7_valid
    · exact cap_adv320B0Span5p34_2_8_valid
    · exact cap_adv320B0Span5p34_2_9_valid
    · exact cap_adv320B0Span5p34_2_10_valid
  have hExtra : model_adv320B0Span5p34_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p34_2.extra.bound := by
    simp only [model_adv320B0Span5p34_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p34_2.signs i (model_adv320B0Span5p34_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p34_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p34_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p34_2 valid_adv320B0Span5p34_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p34_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p34_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p34_2 p ha hb X h

#print axioms solution
