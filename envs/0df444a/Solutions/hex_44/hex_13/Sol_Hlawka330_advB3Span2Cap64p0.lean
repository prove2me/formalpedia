-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:21:44.910829+00:00
-- url     : https://prove2.me/submissions/ba278e2a-cd39-411e-b6f6-15706808265f

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩

private def model_Hlawka330_advB3Span2Cap64p0_0 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2267606241366658256069007953330274526051396772334999 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_0_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 7 1016015153476322834316954423587765705390240798961936401087055134004085568036559901227673498212087044354048 (-34616185866147939/7812500000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_0 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_0_0

private theorem support_Hlawka330_advB3Span2Cap64p0_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_0_0.Valid model_Hlawka330_advB3Span2Cap64p0_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_0) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_0_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_0 : tree_Hlawka330_advB3Span2Cap64p0_0.Valid model_Hlawka330_advB3Span2Cap64p0_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_0_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_0.orders model_Hlawka330_advB3Span2Cap64p0_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_0.orders model_Hlawka330_advB3Span2Cap64p0_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_0.orders model_Hlawka330_advB3Span2Cap64p0_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_0.signs i (model_Hlawka330_advB3Span2Cap64p0_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_0 valid_Hlawka330_advB3Span2Cap64p0_0

private def model_Hlawka330_advB3Span2Cap64p0_1 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 32167970303038368146670479 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_1_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 9803083716155032975652030872241316783040279313001281184138598266187717017237272406363241968680371055970834944688019108838216549080365824070954802009674523498976747613332414512648519680 (-1110915901639918891563/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_1 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_1_0

private theorem support_Hlawka330_advB3Span2Cap64p0_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_1_0.Valid model_Hlawka330_advB3Span2Cap64p0_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_1 : tree_Hlawka330_advB3Span2Cap64p0_1.Valid model_Hlawka330_advB3Span2Cap64p0_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_1.orders model_Hlawka330_advB3Span2Cap64p0_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_1.orders model_Hlawka330_advB3Span2Cap64p0_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_1.orders model_Hlawka330_advB3Span2Cap64p0_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_1.signs i (model_Hlawka330_advB3Span2Cap64p0_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_1 valid_Hlawka330_advB3Span2Cap64p0_1

private def model_Hlawka330_advB3Span2Cap64p0_2 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 173076821459986120349391909725826569277234155708170061029376606554366948337307 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 440733872065380164131880056812993828098706540531182105773760651416580256164675960777629879173911064080000092293420160313475881525542752737771640004725654794453908336640 (-217809124112802338499/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_2 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_2_0

private theorem support_Hlawka330_advB3Span2Cap64p0_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_2_0.Valid model_Hlawka330_advB3Span2Cap64p0_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_2 : tree_Hlawka330_advB3Span2Cap64p0_2.Valid model_Hlawka330_advB3Span2Cap64p0_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_2.orders model_Hlawka330_advB3Span2Cap64p0_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_2.orders model_Hlawka330_advB3Span2Cap64p0_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_2.orders model_Hlawka330_advB3Span2Cap64p0_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_2.signs i (model_Hlawka330_advB3Span2Cap64p0_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_2 valid_Hlawka330_advB3Span2Cap64p0_2

private def model_Hlawka330_advB3Span2Cap64p0_3 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 290997986989017439273403215389912948243521300724581203127585660523225607563395 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_3_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 133331556065818810664644301279534973095284427026802977638228705278204889904728648292764180557403891258985225415627010641660432050285324127636758814574942367292359680000 (-1394313999905595609/312500000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_3 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_3_0

private theorem support_Hlawka330_advB3Span2Cap64p0_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_3_0.Valid model_Hlawka330_advB3Span2Cap64p0_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_3 : tree_Hlawka330_advB3Span2Cap64p0_3.Valid model_Hlawka330_advB3Span2Cap64p0_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_3.orders model_Hlawka330_advB3Span2Cap64p0_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_3.orders model_Hlawka330_advB3Span2Cap64p0_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_3.orders model_Hlawka330_advB3Span2Cap64p0_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_3.signs i (model_Hlawka330_advB3Span2Cap64p0_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_3 valid_Hlawka330_advB3Span2Cap64p0_3
private def cap_Hlawka330_advB3Span2Cap64p0_4_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_4_0_valid : cap_Hlawka330_advB3Span2Cap64p0_4_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_4_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p0_4_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_4_1_valid : cap_Hlawka330_advB3Span2Cap64p0_4_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_4_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p0_4_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_4_2_valid : cap_Hlawka330_advB3Span2Cap64p0_4_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_4_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p0_4_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_4_3_valid : cap_Hlawka330_advB3Span2Cap64p0_4_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_4_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p0_4 : ChartReplay 64 16 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 883463102300023674424691994248726650860717186160727234076375967631302886606837402022965585507641560262850698302705972388219394109450966056168482368087072060335271075195745304152707471351636879241130269579296445504360857324388761213038317786001696659229187661031757898182793938493697876978073327986598605591629594822613175923305933392103400791756874543648657141833635940073872138412390354430577697478584711485912799 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p0_4_0,cap_Hlawka330_advB3Span2Cap64p0_4_1,cap_Hlawka330_advB3Span2Cap64p0_4_2,cap_Hlawka330_advB3Span2Cap64p0_4_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_4_0 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 1079034167203858459014819152731957648744092726103845409309598753966247779650033832682023100030802176193123886809039611913962593115656083664595554802369105667932475536295153782251641141741227363188474988351447145192868671404586986927687834980016257 (-111429803924602713/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_4_1 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 546153959287636205288038155991575526957012570228373708312171854578390923801331103861782087859270080584189479439151221301092017578727072022211785226004525927482859730140068780034624732364772405449309427481705162671631355609327004172168051221823745 (-220846633619230983/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_4_2 : ReplayLeaf 16 4 := (decodeReplayLeaf 13 12764800709603851562818972887296149742481532382712646046320767233500729855972599401584704787569444504715591122765586318555511456128609100200820402534434056453245151031420445374611697421679375887593730 (-70714170790668361359/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_4 : ChartTree 16 4 :=
  .split 1 true
    (.leaf leaf_Hlawka330_advB3Span2Cap64p0_4_0)
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p0_4_1)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p0_4_2))

private theorem support_Hlawka330_advB3Span2Cap64p0_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_4_0.Valid model_Hlawka330_advB3Span2Cap64p0_4 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p0_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p0_4_1.Valid model_Hlawka330_advB3Span2Cap64p0_4 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p0_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p0_4_2.Valid model_Hlawka330_advB3Span2Cap64p0_4 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p0_4_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_4 : tree_Hlawka330_advB3Span2Cap64p0_4.Valid model_Hlawka330_advB3Span2Cap64p0_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p0_4_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p0_4_1_valid,leaf_Hlawka330_advB3Span2Cap64p0_4_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_4.orders model_Hlawka330_advB3Span2Cap64p0_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_4.orders model_Hlawka330_advB3Span2Cap64p0_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_4.orders model_Hlawka330_advB3Span2Cap64p0_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p0_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_4.signs i (model_Hlawka330_advB3Span2Cap64p0_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_4 valid_Hlawka330_advB3Span2Cap64p0_4

private def model_Hlawka330_advB3Span2Cap64p0_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 198270760929096373604341313614574989400560911872470105673237957224588980909575 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 11 2526002038740576231417971630449871051878228523018223100072564527206598464646633808602691592549337834103029644417807729525000984573381909034008755376503348981901457305600 (-113060928388995352707/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_5 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_5_0

private theorem support_Hlawka330_advB3Span2Cap64p0_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_5_0.Valid model_Hlawka330_advB3Span2Cap64p0_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_5 : tree_Hlawka330_advB3Span2Cap64p0_5.Valid model_Hlawka330_advB3Span2Cap64p0_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_5.orders model_Hlawka330_advB3Span2Cap64p0_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_5.orders model_Hlawka330_advB3Span2Cap64p0_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_5.orders model_Hlawka330_advB3Span2Cap64p0_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_5.signs i (model_Hlawka330_advB3Span2Cap64p0_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_5 valid_Hlawka330_advB3Span2Cap64p0_5

private def model_Hlawka330_advB3Span2Cap64p0_6 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 31781676444029959320516558 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_6_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 16757705937237693779444650457110280232821503342993482160496302202402704791129842921805350280888955922077601837801523225654674904775675160614988832366890200512069777596815690570210553856 (-135385313487952548987/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_6 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_6_0

private theorem support_Hlawka330_advB3Span2Cap64p0_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_6_0.Valid model_Hlawka330_advB3Span2Cap64p0_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_6 : tree_Hlawka330_advB3Span2Cap64p0_6.Valid model_Hlawka330_advB3Span2Cap64p0_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_6.orders model_Hlawka330_advB3Span2Cap64p0_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_6.orders model_Hlawka330_advB3Span2Cap64p0_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_6.orders model_Hlawka330_advB3Span2Cap64p0_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_6.signs i (model_Hlawka330_advB3Span2Cap64p0_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_6 valid_Hlawka330_advB3Span2Cap64p0_6

private def model_Hlawka330_advB3Span2Cap64p0_7 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 33703596594777629718668954 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_7_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 13354257071259628849332577051550516322470274453037188613135249773642390839494649357266584620173190926357813044036746311198052689074788015952361927925955782857707428701264610084448739328 (-1115516487356811679497/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_7 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_7_0

private theorem support_Hlawka330_advB3Span2Cap64p0_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_7_0.Valid model_Hlawka330_advB3Span2Cap64p0_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_7 : tree_Hlawka330_advB3Span2Cap64p0_7.Valid model_Hlawka330_advB3Span2Cap64p0_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_7.orders model_Hlawka330_advB3Span2Cap64p0_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_7.orders model_Hlawka330_advB3Span2Cap64p0_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_7.orders model_Hlawka330_advB3Span2Cap64p0_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_7.signs i (model_Hlawka330_advB3Span2Cap64p0_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_7 valid_Hlawka330_advB3Span2Cap64p0_7

private def model_Hlawka330_advB3Span2Cap64p0_8 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 31060388019904603031822910 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_8_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 11177243892066251265712513998096564563024468306032009843246755329746718031778454360061509897898918390986928025423390839164482417241809311599723706479400224940047153149028828157923688448 (-136495957473652892757/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_8 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p0_8_0

private theorem support_Hlawka330_advB3Span2Cap64p0_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_8_0.Valid model_Hlawka330_advB3Span2Cap64p0_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p0_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_8 : tree_Hlawka330_advB3Span2Cap64p0_8.Valid model_Hlawka330_advB3Span2Cap64p0_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p0_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_8.orders model_Hlawka330_advB3Span2Cap64p0_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_8.orders model_Hlawka330_advB3Span2Cap64p0_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_8.orders model_Hlawka330_advB3Span2Cap64p0_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p0_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_8.signs i (model_Hlawka330_advB3Span2Cap64p0_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_8 valid_Hlawka330_advB3Span2Cap64p0_8
private def cap_Hlawka330_advB3Span2Cap64p0_9_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_9_0_valid : cap_Hlawka330_advB3Span2Cap64p0_9_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_9_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p0_9_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_9_1_valid : cap_Hlawka330_advB3Span2Cap64p0_9_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_9_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p0_9_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_9_3_valid : cap_Hlawka330_advB3Span2Cap64p0_9_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_9_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p0_9_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p0_9_4_valid : cap_Hlawka330_advB3Span2Cap64p0_9_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p0_9_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p0_9 : ChartReplay 64 56 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2147515703658686310016109971625107482511658127545270178754783474133800556519845129902996202151983562861788612582005344351165998102534335924156432574471774202328878620701817821416710222990326628951506353311576115675219871250473330720365712541041016923198389322916122095852035038317010307635131744973890666658936088142311658044091583915153644117076613378715756591961613383046321336934858926817857077408878386510665902325412560284885244080199114370172705386185382594942483556538876114586626751759616794623865469635765290033356250809439932790812026629360891447183831519400668740570896977110679368690085152025600696691798686116252804838396490689232091997325230923870488902323791741715209192360363413504389687657914665536212065074319687928306483755022805850864973165862778395119612082590987834948030216886922359005885366836980734335981923554149208664546759951751748893470121824119497016011824540811977971094926996100580891653035963799030535633256028086597155978574638445813462307243494082553946520646176267000951627561677373542112251329541691681268184484842982326828722104942631447563307918536772999983625148296457060358504870022093810490310412536553331522210352466142261174343408718853640003571315544372539006865858647659094961852357764628043253047141298190686111812107674226903147245551431802416885003771207075433957249321379634544031080634305323736586746889810281655268529894985211537121217509482682384492967098485724053647286760173153085005841488450399 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p0_9_0,cap_Hlawka330_advB3Span2Cap64p0_9_1,cap_Hlawka330_advB3Span2Cap64p0_4_1,cap_Hlawka330_advB3Span2Cap64p0_9_3,cap_Hlawka330_advB3Span2Cap64p0_9_4,cap_Hlawka330_advB3Span2Cap64p0_4_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_9_0 : ReplayLeaf 56 6 := (decodeReplayLeaf 12 7163106078701167199969245887207679897626937729593480541419679193396446143598100444292017860718076628604116152621309508529986739948257265226498251730833167755844158347948479736661901568 (-68327788829950900113/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_1 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 514984482102728142921461834732802530775541863203160205966142735591651815407500386993412143999750896737278115792293802290071081904278350214683888561932277349423717558215274001488851341682542778849630068085494542090497021129654306945506690842198272 (-108404724803953944327/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_2 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 665112847492233190802817905004810909923102203123756191234007574982601919577996744686530868433862188888831210310961107536473062309429506028928524295911735557061396300845553276819353827214113978182183774948911480825905706893924706912781229052276865 (-556963985736846870867/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_3 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 385176838603561388096738244062740041557094706298396138532920233279690472236594230139871894720354105435335194169387759098162522151697435433606056667519043458961602083650754017638493964957530246655271534436024286201716135636667574655012780350226690 (-1130599140305491109217/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_4 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1798991719204193297119970411676367496423153879837634119594791432874705115027310359605703186390294240365147932575250724340290035032173041036002882648939435570286928015008062018145720783457571187705177997537277669790764125919485458398290537257861376 (-14137517819634860397/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_5 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1819082082033420905027748764578154501365204246989026284832585762382105171072200221688266709994569314448329184401603070956350342980026476861246069047042904692803603449070027679497184630791024096900393938946096750034881347423003791934196908916105346 (-21486676721441126487/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_6 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 937683800017406186804692418648298751555052814370003363686513996048178589317751980061834779558902370130927692866180539094695895244741610956021362225753362227509347570639946947365004027351680136783527195650543060146034668483247856319223488097587328 (-1125612651455539347951/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_7 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 389116697443863759405815946516792523798480802942533864351506195439664978689857651600743508649090321109763572100354196942615423599927409601839388297116801781668579970206717216404494311050663173020355682632311898650117852629353537950758843859304707 (-226132628179766196471/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_8 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1853419933998134542882225495428220042425677919778992863540711748085978027359206953860956794748517253948321758149244620766876748399704614037405056815151178355784714365155522419436696378614794232125352507736567780009829454789124055139420737875009796 (-565417781179332271797/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_9 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1821601627752588408731317390042996827115996276860795760962447640877288124665602096269729153250575809114920381788645808204394362459161024529318917334566148188210114085567146111873017808292081385174426513018708827978071440552342498797036764708962564 (-107450045950006731/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_10 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 768720950642016015072927688067890531870813234428248784312362991394400777452781743296646782950978322951266412328403669224710727467172460244620432997354394159731570665482935740463689964560830035240602191061748739243555571989481057145035629433827588 (-563476505540224596153/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_11 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1647299261632344425130582303266787553708741835131888690460234356727521934383216635820538005569823065328632550772025726120010423068353041345277717251121946155631831774215594079975277779889277683897704491168448011638838561413881870797433705767862533 (-112174962606088211037/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_9_12 : ReplayLeaf 56 6 := (decodeReplayLeaf 16 1793956222242388469323408286131087053597831453675228264242803885591227573702109437743743544398058516101513468064894631895553444440768802164563612833921753749849866163866024243608016004931191797981018857128751619452375051049234611071802275610759296 (-1125020518514492751/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_9 : ChartTree 56 6 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_2))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_3)
        (.split 2 false
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_4)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_5))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_6))))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_7)
        (.split 2 false
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_8)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_9))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_10)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_11)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_9_12)))

private theorem support_Hlawka330_advB3Span2Cap64p0_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_0.Valid model_Hlawka330_advB3Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p0_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_1_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_1.Valid model_Hlawka330_advB3Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p0_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_2_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_2.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_3_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_3.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p0_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_4_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_4.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_9_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_5_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_5.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_9_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_6_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_6.Valid model_Hlawka330_advB3Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p0_9_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_7_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_7.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_9_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_8_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_8.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p0_9_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_9_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_9.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p0_9_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_10_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_10.Valid model_Hlawka330_advB3Span2Cap64p0_9 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p0_9_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_11_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_11.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p0_9_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_9_12_valid : leaf_Hlawka330_advB3Span2Cap64p0_9_12.Valid model_Hlawka330_advB3Span2Cap64p0_9 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p0_9_12 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_9 : tree_Hlawka330_advB3Span2Cap64p0_9.Valid model_Hlawka330_advB3Span2Cap64p0_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_9_0_valid,leaf_Hlawka330_advB3Span2Cap64p0_9_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_9_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p0_9_3_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_9_4_valid,leaf_Hlawka330_advB3Span2Cap64p0_9_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_9_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_9_7_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_9_8_valid,leaf_Hlawka330_advB3Span2Cap64p0_9_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_9_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p0_9_11_valid,leaf_Hlawka330_advB3Span2Cap64p0_9_12_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_9.orders model_Hlawka330_advB3Span2Cap64p0_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_9.orders model_Hlawka330_advB3Span2Cap64p0_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_9.orders model_Hlawka330_advB3Span2Cap64p0_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p0_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_9.signs i (model_Hlawka330_advB3Span2Cap64p0_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_9 valid_Hlawka330_advB3Span2Cap64p0_9
private def model_Hlawka330_advB3Span2Cap64p0_10 : ChartReplay 64 48 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1956421283132589540502678979114726901860656584456777816005157107535148603723446414972810070761147835959932302771677858294205022302365451211289108930615584066884822370993281922648816709173856485634818080562079046063178677748357516923651099679496401444930901711994962179828248880051697040496125315856262882750109315417759029770881232776064769604513240998153155057483868424420078062390012322030352131284182327595190627218963368620644460016566184260210980304530801203843725269959754304812682330502530606816257071239461377717879131152649599547475803914157809804389175630069979055033966969554274702871129430938241583060702972380189667097286133911132506684080607972693312359296743384316241641271558461177129228719104195524655727306435162369865474989828917019946404841604102970538940752507928746547876871826469910913079161764105273884686444187572192602485005369762714250463448425030718421960592381414059353728426623994894014389366611998166705985534183712076123439595554154857709400186816572760403190825756209650923368879834246375458729962130325370914165756171465771472917893510825264204910491312203565505197154398231054933627915489331322997774535352332458024508193419750411297449755412535652438592138518922292224711471463653671701809179653284299429606 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p0_9_0,cap_Hlawka330_advB3Span2Cap64p0_9_3,cap_Hlawka330_advB3Span2Cap64p0_9_1,cap_Hlawka330_advB3Span2Cap64p0_4_0,cap_Hlawka330_advB3Span2Cap64p0_9_4,cap_Hlawka330_advB3Span2Cap64p0_4_1,cap_Hlawka330_advB3Span2Cap64p0_4_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_10_0 : ReplayLeaf 48 7 := (decodeReplayLeaf 14 28849097239887062150561196724157882744058452436878191696344799010510038796528042143509365312735716490729474458113960549989921951676341383563033363613526791452450563032129149757688604412010429424585099637222041157888 (-273730022728254144597/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_1 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 340256092372858077321583369871256007987079378266183243567741964390379696577556309301379131438139515340924854531307113001493217824248553648380803872589067609021960381259556921469143773185279564144091988271920063353069832728183608790607896020070656 (-22288660227139776453/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_2 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 932748297225163058675874786903424974328575988347482266523308631124847651383889962955278483525052477935330067600071613201800598061048118628770598962873250630107070983445812492247197657319708176416119912759938624474154636596311794081970243536867457 (-279208956610322252067/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_3 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 595132270441541702022368675565019082005619075960417289309367018362541407906933730910458634798630341098419687836278026519434230056097822481863466275344445086847083396359358986314221795731842743732483079612615838090375266617513112437483379324895489 (-564878033508043836879/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_4 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 2604047747696578464860424713798517489915723216783325588363320402463218524613378585585991180021801436423711225567155863360636075331933626579792424684941621884453526073334798978081636177447550210887295294120919006966314007890978992890584249045844228 (-111545944230956029047/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_5 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 1711885675476150024578172525451604054564635555717943190525588850234757183404097327393510672462571502962430560084107712099240287288050185047495042146650822890223819787703725345994085569215509543429344807613247220913688230651059186413291905824325892 (-544619297028509078619/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_6 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 954245559005865830402028485793629481877322204126199771104455730781177243483410381920470148455127460807114239248226956495336297178100666051657230286717556000629460400193303142073675092904435489627537863426165050070565657777420522526832750253261061 (-27850183737544157577/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_7 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 2836979933064487857824509670931771199969192857394207385229999323036013129553024684109442815968484952786377255566253159923320140864211847557322036599361503751931354503573913303080353546040847692393375982476787421938651750366867453354019303283118208 (-70246420345172045733/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_8 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 16678502053477525376267289741852594764208722773784999136876884174433243566473618090050446171877504185182124748615929308601334392255184996783729579825106345470931632851231130401688636725081657771582922108288997072933262252204928969215224689918082 (-134721049184215598247/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_9 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 785266794955403720156305657410282355641192501441320060126605867554769892692703031032142123107912335604898236003336968452897551663061994266214880556800568039140712137651959328481920931613816596092409382392011719318617683462742107225790303253266689 (-55962374417410494771/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_10_10 : ReplayLeaf 48 7 := (decodeReplayLeaf 16 445920288191793141279722964318298953025151324665626894691042331654534611859969365844545348802092023081714727601275923754164253942469926278235300623508478401971356015453117510813952295813906933574610364604046808519358206384390058446417568623845636 (-45161031016961851551/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_10 : ChartTree 48 7 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_2))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_3)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_5))))
    (.split 0 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_6)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_8)))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_9)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_10_10)))

private theorem support_Hlawka330_advB3Span2Cap64p0_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_0.Valid model_Hlawka330_advB3Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p0_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_1_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_1.Valid model_Hlawka330_advB3Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p0_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_2_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_2.Valid model_Hlawka330_advB3Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_3_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_3.Valid model_Hlawka330_advB3Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_4_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_4.Valid model_Hlawka330_advB3Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p0_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_5_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_5.Valid model_Hlawka330_advB3Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p0_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_6_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_6.Valid model_Hlawka330_advB3Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p0_10_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_7_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_7.Valid model_Hlawka330_advB3Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_10_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_8_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_8.Valid model_Hlawka330_advB3Span2Cap64p0_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_10_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_9_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_9.Valid model_Hlawka330_advB3Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_10_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_10_10_valid : leaf_Hlawka330_advB3Span2Cap64p0_10_10.Valid model_Hlawka330_advB3Span2Cap64p0_10 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_10) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_10_10 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_10 : tree_Hlawka330_advB3Span2Cap64p0_10.Valid model_Hlawka330_advB3Span2Cap64p0_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_10_0_valid,leaf_Hlawka330_advB3Span2Cap64p0_10_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_10_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p0_10_3_valid,⟨leaf_Hlawka330_advB3Span2Cap64p0_10_4_valid,leaf_Hlawka330_advB3Span2Cap64p0_10_5_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_10_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p0_10_7_valid,leaf_Hlawka330_advB3Span2Cap64p0_10_8_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p0_10_9_valid,leaf_Hlawka330_advB3Span2Cap64p0_10_10_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_10.orders model_Hlawka330_advB3Span2Cap64p0_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_10.orders model_Hlawka330_advB3Span2Cap64p0_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_10.orders model_Hlawka330_advB3Span2Cap64p0_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p0_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_10.signs i (model_Hlawka330_advB3Span2Cap64p0_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_10 valid_Hlawka330_advB3Span2Cap64p0_10
private def model_Hlawka330_advB3Span2Cap64p0_11 : ChartReplay 64 65 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 254634709664087192878046492374650932784075408190173875484933722971704168352767786260552995206301457258303074920871904634796519088482325579361589176774816930158970561719909125167386239886792181897712549123020940188929864810041105117787771562185528834539312181669376276281384927507730174510630754329437337834069185699741112419437285564362012649967535383498155554534386087412760709663120625494480119712137523308342122665218159938330095291458582566041155175160675643060921984744479856255291152107004465398552061184706052676085126330352052542001738387982715624286804967711717724310142335161248279502998606252165402543628474991922858595678424471917373184824794218276706452387914692210431136938360793867780307819914381238572387727242725846481397407410902572117884435054421475847427273023547366398605712072987379772717876902925097542331607484337384049885961522671343237110610026723920009689926869480186996742715985976610108126019641446784308314765516746802862900063586006089064434164809385332682863364888653666098590682680976729885711336400872349992949640728237405465671519616994432829768117390868387362586406759577311114273928998727279772861059514054447281867615906974750179833578842446033645804016173275791708569468283807845199800062248421191094047600155401355409353026108692399645487822690652219770527909178033849222255420437419299713664085346433449680332231468719602979845752749589863632294761273586069893594631281835471401783529035542118542094714156450458495547790088821446590127953789646497241158159505967641352841761932997009442078768729227358120225038289904468783786775451539951754950111607049126529723479650681116692374844500670535529583332041225548044234143514302346263094761259967 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p0_9_0,cap_Hlawka330_advB3Span2Cap64p0_9_1,cap_Hlawka330_advB3Span2Cap64p0_4_1,cap_Hlawka330_advB3Span2Cap64p0_9_3,cap_Hlawka330_advB3Span2Cap64p0_9_4,cap_Hlawka330_advB3Span2Cap64p0_4_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p0_11_0 : ReplayLeaf 65 6 := (decodeReplayLeaf 12 1975127954270239322968508594384876073607071389688583880502013319473464074773602305154419245921252599703743525655513235530339210809110351127259761324195095309697283330674560664196841728 (-1095441220370820647013/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_1 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1266063663075029444998295157827975491406468280761464015403194680132648238957655807384587116424294580326259728550173947754413635653712565181733388279001398995512171603512193642098193174507400939555320448157233881356468580830316268067212059103691008 (-135973533997503750663/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_2 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 402175977663727203865149005191507592306709441454301918719328552137210223787684417050585752255700270666641434337101396953697913477141820799142677975478853175114824912901377150003107817423789102027091002143119854730923428058962289193675755560042625 (-140141062276819813959/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_3 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 280615105202150368338633084245330615237309826615615223770266044249905468400909986762387979442206548597817069733257451862405696366502174065547616217506073151098728069364271803699737104249168573644768081753913045579197871435386071738049358112878848 (-2236383730557089115639/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_4 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 319854598948314482132061937426231454131022051961707638277392382764622931936064332549079251465372078960467245521467258950253991590236046800263789665401305111216309007600021687141645788515825549366128892389714941544507195861295194416825139494584450 (-108348973278712134069/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_5 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1524354750129013381772182400202114530797988321049154376643397602523752106488061612367157671234303091811559423561430580590497917583532870086655195713452797473540182203134660435724128450653389432246204812077864630410418025531633564315387951903850752 (-226274272227747346017/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_6 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 469757840709915899610603081450579460790452739358974926343917323720920765295520625396096692793293233183717577811201720030484809792579227693686714199688983916295026319418821383959594727394151655299032381362802417649562156784431825099136176045990144 (-561696680007815988351/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_7 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 188299805433076495916257500288567127670850198871386108596134091763068164450984889280389000941088535511476660868584117162819076506023198757796709757807238862064231125544067297182835873076163135184916589192660996671026624878036075149138747180785794 (-1105666287034017440577/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_8 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 283054087762564525291619116285334151782042177199231580005358428027151783012904975111281458174974547480513883654768711731725722221194500768568696988481465652644626358596090044982353765761817064192152833480537895436734358092753564179441323573969155 (-17479041498103573221/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_9 : ReplayLeaf 65 6 := (decodeReplayLeaf 11 1646984199349455187374482370940102877693673654038216154038721178355675235258463204975837959360262771957999282821769541203579746169159490169755982630178068267832276123907 (-1087716084375581067069/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_10 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1519808049881456184957827614249016139869959337904513032080289527866387844301604394000092961836317741870278962450539572210744779963778890674149756758658105258736354494283186445899636178468088865128295218623732420757004477865940154051598926235009284 (-1131404046173243103693/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_11 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 501795383976873562405052338180994400913993395364304313170919225696385644530370207222393815487440467368701355304977664843705895523954791589973159675818555365777086776095482172503310852949420154899142855307591821913779864756977135060017894757732864 (-2246854232031278730813/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_12 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1462332682726346495790461768090527034007813360237882910528003454495814020625134212408132462740674495107805825775397033366559136547894743579429236766343911317396447358731004345487888718376845164021200127646078273493377581558510731856248793417031940 (-4371821534990738769/976562500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_13 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 167249587135622602771682653541530872053399389469695713893225024134559791853803402050521839871490325631947201383562016904304164020662819936465680695529279328011406730141244417533421185193752238025752494274960595752654541196445897062990305348931845 (-112515176984824741341/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_14 : ReplayLeaf 65 6 := (decodeReplayLeaf 16 1285675335399383669869230960875188539925886959792697853439238775123362458514856730401845763454559696418861083955159041004806071280509789690992217431169894662689400755596251649125232456539313735091366475916793795764403489110811021999707469344899331 (-560840609419561317357/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p0_11_15 : ReplayLeaf 65 6 := (decodeReplayLeaf 12 5089453739437783690268308850021627975391541041927874932866582620260545632154884831265177909469734095957112141752733023823758345090147689611651875423571038073063648274111482192699818244 (-1119227017183235020443/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p0_11 : ChartTree 65 6 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_4))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_5)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_6))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_7))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_8)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_9))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_10)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_11))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_12)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_13)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_14)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p0_11_15))))

private theorem support_Hlawka330_advB3Span2Cap64p0_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p0_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_0.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p0_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_1_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_1.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p0_11_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_2_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_2.Valid model_Hlawka330_advB3Span2Cap64p0_11 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_11_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_3_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_3.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_11_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_4_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_4.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_11_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_5_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_5.Valid model_Hlawka330_advB3Span2Cap64p0_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p0_11_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_6_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_6.Valid model_Hlawka330_advB3Span2Cap64p0_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p0_11_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_7_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_7.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_11_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_8_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_8.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p0_11_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_9_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_9.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p0_11_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_10_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_10.Valid model_Hlawka330_advB3Span2Cap64p0_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p0_11_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_11_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_11.Valid model_Hlawka330_advB3Span2Cap64p0_11 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p0_11_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_12_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_12.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p0_11_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_13_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_13.Valid model_Hlawka330_advB3Span2Cap64p0_11 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p0_11_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_14_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_14.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p0_11_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p0_11_15_valid : leaf_Hlawka330_advB3Span2Cap64p0_11_15.Valid model_Hlawka330_advB3Span2Cap64p0_11 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p0_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p0_11_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p0_11 : tree_Hlawka330_advB3Span2Cap64p0_11.Valid model_Hlawka330_advB3Span2Cap64p0_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_11_0_valid,leaf_Hlawka330_advB3Span2Cap64p0_11_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_11_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_11_3_valid,leaf_Hlawka330_advB3Span2Cap64p0_11_4_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_11_5_valid,leaf_Hlawka330_advB3Span2Cap64p0_11_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_11_7_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_11_8_valid,leaf_Hlawka330_advB3Span2Cap64p0_11_9_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p0_11_10_valid,leaf_Hlawka330_advB3Span2Cap64p0_11_11_valid⟩,leaf_Hlawka330_advB3Span2Cap64p0_11_12_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p0_11_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p0_11_14_valid,leaf_Hlawka330_advB3Span2Cap64p0_11_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p0_11.orders model_Hlawka330_advB3Span2Cap64p0_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p0_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p0_11.orders model_Hlawka330_advB3Span2Cap64p0_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p0_11.orders model_Hlawka330_advB3Span2Cap64p0_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p0_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_9_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p0_4_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p0_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p0_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p0_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p0_11.signs i (model_Hlawka330_advB3Span2Cap64p0_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p0_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p0_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p0_11 valid_Hlawka330_advB3Span2Cap64p0_11
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 12) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 12 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 12 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![false,true,false]],![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p0_11 p ha hb X h

#print axioms solution
