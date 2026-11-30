-- Prove2me | solution 1 for Hlawka330.advB0Span2p106
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:51:25.206456+00:00
-- url     : https://prove2.me/submissions/30561a9b-ed18-4311-bea6-a7d0c8ce28d5

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩

private def model_adv330B0Span2p106_0 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 175204799074349348629481728734763096114915306955247861677685154885204325707968 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_0_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 645303912224705531763480302457663308694002624290506683954381371651843194019647559966714636339806431466781707597954704546085578182357767136924618373546929073064661538389178456486169135664358419043670707563884174846994730498690576384 (-259584743031832523157/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_0 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_0_0

private theorem support_adv330B0Span2p106_0 : ∀ j, ((model_adv330B0Span2p106_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_0_0_valid : leaf_adv330B0Span2p106_0_0.Valid model_adv330B0Span2p106_0 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_0) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_0_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_0 : tree_adv330B0Span2p106_0.Valid model_adv330B0Span2p106_0 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_0_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_0.orders model_adv330B0Span2p106_0.signs := by
    simpa only [model_adv330B0Span2p106_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_0.orders model_adv330B0Span2p106_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_0.orders model_adv330B0Span2p106_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_0.extra.bound := by
    simp only [model_adv330B0Span2p106_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_0.signs i (model_adv330B0Span2p106_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_0 valid_adv330B0Span2p106_0

private def model_adv330B0Span2p106_1 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2039983157577465400417899474948466646200830339336043367344650432813256863948270656840545581627250973182 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_1_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2971964560456706524422943492272948678060505495712142057749554388225172829755696006303276276763415036220992516486774303726159531141874531871838536497228552818737651052743762045715601076190071901059618520105253417799324780613139543121972977516392448 (-2028591866480739321081/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_1 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p106_1_0

private theorem support_adv330B0Span2p106_1 : ∀ j, ((model_adv330B0Span2p106_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_1_0_valid : leaf_adv330B0Span2p106_1_0.Valid model_adv330B0Span2p106_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_1_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_1 : tree_adv330B0Span2p106_1.Valid model_adv330B0Span2p106_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_1_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_1.orders model_adv330B0Span2p106_1.signs := by
    simpa only [model_adv330B0Span2p106_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_1.orders model_adv330B0Span2p106_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_1.orders model_adv330B0Span2p106_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_1.extra.bound := by
    simp only [model_adv330B0Span2p106_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_1.signs i (model_adv330B0Span2p106_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_1 valid_adv330B0Span2p106_1

private def model_adv330B0Span2p106_2 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_2_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 760731167693575232192308895110643978464835067747074274132381867150454964408110194956250329935816945458516226563039295619186391621262480787551198845185067508879867466617727608883017927498260527094810125519457282857068014192075444258 (-394598725955000696457/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_2 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p106_2_0

private theorem support_adv330B0Span2p106_2 : ∀ j, ((model_adv330B0Span2p106_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_2_0_valid : leaf_adv330B0Span2p106_2_0.Valid model_adv330B0Span2p106_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_2 : tree_adv330B0Span2p106_2.Valid model_adv330B0Span2p106_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_2.orders model_adv330B0Span2p106_2.signs := by
    simpa only [model_adv330B0Span2p106_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_2.orders model_adv330B0Span2p106_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_2.orders model_adv330B0Span2p106_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_2.extra.bound := by
    simp only [model_adv330B0Span2p106_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_2.signs i (model_adv330B0Span2p106_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_2 valid_adv330B0Span2p106_2

private def model_adv330B0Span2p106_3 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_3_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 162685801683307798635058917145310349327135330046993048751062696314485080843786506503392325987988983770755057823633523717714364204169499313725856313397424822082399112001661297590875312437836987647071809388494977167403 (-1900220081134104567/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_3 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_3_0

private theorem support_adv330B0Span2p106_3 : ∀ j, ((model_adv330B0Span2p106_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_3_0_valid : leaf_adv330B0Span2p106_3_0.Valid model_adv330B0Span2p106_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_3 : tree_adv330B0Span2p106_3.Valid model_adv330B0Span2p106_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_3.orders model_adv330B0Span2p106_3.signs := by
    simpa only [model_adv330B0Span2p106_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_3.orders model_adv330B0Span2p106_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_3.orders model_adv330B0Span2p106_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_3.extra.bound := by
    simp only [model_adv330B0Span2p106_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_3.signs i (model_adv330B0Span2p106_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_3 valid_adv330B0Span2p106_3

private def model_adv330B0Span2p106_4 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 70064661289333648898185302919544583103069138663737875002223893308415105945272 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_4_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3240748705910357761917372767279812888054609093509475445924624823500741013669307513928249436519976877261281498691238868166040255530598282539402657381934726947519543379459932687205254137574655087116937223464076351114642970346821506808995056899809314 (-97566857513050684743/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_4 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_4_0

private theorem support_adv330B0Span2p106_4 : ∀ j, ((model_adv330B0Span2p106_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_4_0_valid : leaf_adv330B0Span2p106_4_0.Valid model_adv330B0Span2p106_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_4 : tree_adv330B0Span2p106_4.Valid model_adv330B0Span2p106_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_4.orders model_adv330B0Span2p106_4.signs := by
    simpa only [model_adv330B0Span2p106_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_4.orders model_adv330B0Span2p106_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_4.orders model_adv330B0Span2p106_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_4.extra.bound := by
    simp only [model_adv330B0Span2p106_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_4.signs i (model_adv330B0Span2p106_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_4 valid_adv330B0Span2p106_4

private def model_adv330B0Span2p106_5 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 24712265498477112072192483366140268538612431801892325129458684076930983598605629229402468305193930244435 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_5_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2656511086175055292504792668469927096267897102565470678595290834546585897362131484784869531146937232572068719333555470675766991804133277103477060771388818513396600304931640284396089001735209162885086782406920863355409903897661547827472421901574178 (-104349998203690107513/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_5 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p106_5_0

private theorem support_adv330B0Span2p106_5 : ∀ j, ((model_adv330B0Span2p106_5.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_5_0_valid : leaf_adv330B0Span2p106_5_0.Valid model_adv330B0Span2p106_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_5_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_5 : tree_adv330B0Span2p106_5.Valid model_adv330B0Span2p106_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_5_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_5 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_5.orders model_adv330B0Span2p106_5.signs := by
    simpa only [model_adv330B0Span2p106_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_5.orders model_adv330B0Span2p106_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_5.orders model_adv330B0Span2p106_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_5.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_5.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_5.extra.bound := by
    simp only [model_adv330B0Span2p106_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_5.signs i (model_adv330B0Span2p106_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_5 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_5 valid_adv330B0Span2p106_5
private def cap_adv330B0Span2p106_6_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_0_valid : cap_adv330B0Span2p106_6_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_1_valid : cap_adv330B0Span2p106_6_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_2_valid : cap_adv330B0Span2p106_6_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_3_valid : cap_adv330B0Span2p106_6_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_3) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_4_valid : cap_adv330B0Span2p106_6_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_5_valid : cap_adv330B0Span2p106_6_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_6_valid : cap_adv330B0Span2p106_6_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_6) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p106_6_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p106_6_7_valid : cap_adv330B0Span2p106_6_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p106_6_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p106_6 : ChartReplay 64 25 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 60635641290205118670219192299986223326084054558420380928206328845204912500653352688904270506152906975431292711179024372052730830857993808137138084480676983604868380185836012743640247009943533160640138684067236046346774141087030501630518813786701380362610486737028775410880711229710428254965726494314901477755041805517292646603816620453644799609977251602364267461508903803142155987338341022422576893260216683906314304796335749724046260452480064177375541811642446534095057708772446715263619435122329085360218985572051836938098309968961294580741313316325879254250759371502069780131439842924506210737165117799822530790876289128014175706428823145250802 j.val
  caps := ![cap_adv330B0Span2p106_6_0,cap_adv330B0Span2p106_6_1,cap_adv330B0Span2p106_6_2,cap_adv330B0Span2p106_6_3,cap_adv330B0Span2p106_6_4,cap_adv330B0Span2p106_6_5,cap_adv330B0Span2p106_6_6,cap_adv330B0Span2p106_6_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_6_0 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 3522351796548043315559583776361590262470302735580717888788487179243834974524076012311705635863100524567661811896830507040856957313104634859927716723519264048963129963045621036696823128293632192491994410688918777024663144913846907308996690761261186 (-1035544659935687122551/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_1 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 3491940102737727815020205057903005027006121115407800976922058431754354485869607785351683089405129359233513897744932631256721901451611421361274843537426403328168300259821509261658166988686535602612203561686817880474357227766001619826097348490858625 (-2010951003695492121/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_2 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 2339193328826923874238912379925574922728298571513755822080067061185578479078220482197279583829595123342765776585548434309723570502933999681120503276067960532781828551143909258486698710239415809326416841196379830752369469457415310661459208978788482 (-419238285367213963167/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_3 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 2210353459063122708619424627725673466952074506211816695416123335096028916426786182785875771953325098636877499904754994488030802303568865899302362094336335318992029939300857441272114517409971369760918392954423193297936705651298807613474375130755201 (-408086882252004326187/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_4 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 2340972177958483791574031734326009125056905481395730503889978379370039793161440735623029020860404502851107724758900899647162806547259741926532406787949630891438253341442678511140138110817139777711803946257114624559376077100029079422411698811535489 (-2048845548519877978197/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_5 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 2993460207327664062399129307229528413311829809974634327121635990581604726436211951737732896453919869516251434096034394987482951355566981370418248404360970061345657570160716256971976512571751858337734290568732999614942273044811088594962574372122753 (-408678339993099549/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_6 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 1671554867399092537861661481654779361295467361080473061012117128512021633548362038722348652763863370299860881253594049016555670794907715260581552642096929603234408692079285591814705498525757914902244512408651766710176385759392171827280061032403074 (-52322277289244904531/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p106_6_7 : ReplayLeaf 25 8 := (decodeReplayLeaf 16 1952334223831934934188856964271076212223244102750395655271091843513696796756219097744036382479873788637917749265999368986744123133458364313337256225112079881541032697906413816685142197322452802338628135156964294275482224858452996115647603589419137 (-199006090409188606029/50000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_6 : ChartTree 25 8 :=
  .split 2 false
    (.leaf leaf_adv330B0Span2p106_6_0)
    (.split 1 false
      (.leaf leaf_adv330B0Span2p106_6_1)
      (.split 2 true
        (.leaf leaf_adv330B0Span2p106_6_2)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p106_6_3)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv330B0Span2p106_6_4)
              (.split 1 false
                (.leaf leaf_adv330B0Span2p106_6_5)
                (.leaf leaf_adv330B0Span2p106_6_6)))
            (.leaf leaf_adv330B0Span2p106_6_7)))))

private theorem support_adv330B0Span2p106_6 : ∀ j, ((model_adv330B0Span2p106_6.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_6_0_valid : leaf_adv330B0Span2p106_6_0.Valid model_adv330B0Span2p106_6 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B0Span2p106_6_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_1_valid : leaf_adv330B0Span2p106_6_1.Valid model_adv330B0Span2p106_6 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p106_6_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_2_valid : leaf_adv330B0Span2p106_6_2.Valid model_adv330B0Span2p106_6 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p106_6_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_3_valid : leaf_adv330B0Span2p106_6_3.Valid model_adv330B0Span2p106_6 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p106_6_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_4_valid : leaf_adv330B0Span2p106_6_4.Valid model_adv330B0Span2p106_6 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B0Span2p106_6_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_5_valid : leaf_adv330B0Span2p106_6_5.Valid model_adv330B0Span2p106_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p106_6_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_6_valid : leaf_adv330B0Span2p106_6_6.Valid model_adv330B0Span2p106_6 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv330B0Span2p106_6_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p106_6_7_valid : leaf_adv330B0Span2p106_6_7.Valid model_adv330B0Span2p106_6 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_6) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_adv330B0Span2p106_6_7 (by decide +kernel)

private theorem valid_adv330B0Span2p106_6 : tree_adv330B0Span2p106_6.Valid model_adv330B0Span2p106_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p106_6_0_valid,⟨leaf_adv330B0Span2p106_6_1_valid,⟨leaf_adv330B0Span2p106_6_2_valid,⟨leaf_adv330B0Span2p106_6_3_valid,⟨⟨leaf_adv330B0Span2p106_6_4_valid,⟨leaf_adv330B0Span2p106_6_5_valid,leaf_adv330B0Span2p106_6_6_valid⟩⟩,leaf_adv330B0Span2p106_6_7_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p106_6 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_6.orders model_adv330B0Span2p106_6.signs := by
    simpa only [model_adv330B0Span2p106_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_6.orders model_adv330B0Span2p106_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_6.orders model_adv330B0Span2p106_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_6.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p106_6_0_valid
    · exact cap_adv330B0Span2p106_6_1_valid
    · exact cap_adv330B0Span2p106_6_2_valid
    · exact cap_adv330B0Span2p106_6_3_valid
    · exact cap_adv330B0Span2p106_6_4_valid
    · exact cap_adv330B0Span2p106_6_5_valid
    · exact cap_adv330B0Span2p106_6_6_valid
    · exact cap_adv330B0Span2p106_6_7_valid
  have hExtra : model_adv330B0Span2p106_6.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_6.extra.bound := by
    simp only [model_adv330B0Span2p106_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_6.signs i (model_adv330B0Span2p106_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_6 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_6 valid_adv330B0Span2p106_6

private def model_adv330B0Span2p106_7 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3517520727275816221064706842091839194331713589649812 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_7_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3302294869829809581790067285640524608957712920268648507308525344803057563223771822981179365271255452784341200311775090942759075116903005118996664585585961866146429558586287747651070182221061831130958906658465980541645054650097592865576712382787618 (-516980068150442689917/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_7 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_7_0

private theorem support_adv330B0Span2p106_7 : ∀ j, ((model_adv330B0Span2p106_7.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_7_0_valid : leaf_adv330B0Span2p106_7_0.Valid model_adv330B0Span2p106_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_7) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_7_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_7 : tree_adv330B0Span2p106_7.Valid model_adv330B0Span2p106_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_7_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_7 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_7.orders model_adv330B0Span2p106_7.signs := by
    simpa only [model_adv330B0Span2p106_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_7.orders model_adv330B0Span2p106_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_7.orders model_adv330B0Span2p106_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_7.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_7.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_7.extra.bound := by
    simp only [model_adv330B0Span2p106_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_7.signs i (model_adv330B0Span2p106_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_7 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_7 valid_adv330B0Span2p106_7

private def model_adv330B0Span2p106_8 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_8_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 764758882132567248449225898911707967820493104046169013877964637745968244379679534280144171799063529717799628491727195868165885000593884327037043784472854893735242142878392948730815632331239112078990515308504064241959575454694146082 (-123964983327959644821/31250000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_8 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_8_0

private theorem support_adv330B0Span2p106_8 : ∀ j, ((model_adv330B0Span2p106_8.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_8_0_valid : leaf_adv330B0Span2p106_8_0.Valid model_adv330B0Span2p106_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_8_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_8 : tree_adv330B0Span2p106_8.Valid model_adv330B0Span2p106_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_8_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_8 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_8.orders model_adv330B0Span2p106_8.signs := by
    simpa only [model_adv330B0Span2p106_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_8.orders model_adv330B0Span2p106_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_8.orders model_adv330B0Span2p106_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_8.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_8.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_8.extra.bound := by
    simp only [model_adv330B0Span2p106_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_8.signs i (model_adv330B0Span2p106_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_8 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_8 valid_adv330B0Span2p106_8

private def model_adv330B0Span2p106_9 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 869697513925111974606639183146812673537970249222741400428983592904599451311411354982187339166229448084083429297033437928480086720 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_9_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2560819270597532094182373757365532793472583494009900159557845005168000370168887256638295534657812406648018043162853310299201015505087759621825760417322380837487437635872031380745658336156629368218304906954669802934303518136739213103017274595758080 (-2092969125064633513569/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_9 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p106_9_0

private theorem support_adv330B0Span2p106_9 : ∀ j, ((model_adv330B0Span2p106_9.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_9_0_valid : leaf_adv330B0Span2p106_9_0.Valid model_adv330B0Span2p106_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_9_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_9 : tree_adv330B0Span2p106_9.Valid model_adv330B0Span2p106_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_9_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_9 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_9.orders model_adv330B0Span2p106_9.signs := by
    simpa only [model_adv330B0Span2p106_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_9.orders model_adv330B0Span2p106_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_9.orders model_adv330B0Span2p106_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_9.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_9.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_9.extra.bound := by
    simp only [model_adv330B0Span2p106_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_9.signs i (model_adv330B0Span2p106_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_9 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_9 valid_adv330B0Span2p106_9

private def model_adv330B0Span2p106_10 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 172586830155846905841760271699314444285901809656445573166690046607647704100044 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_10_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2586141029359462958871548498354348212734437199734090525543766735932099536686926989522590404500059042735038716590352919915770169590598433273682618106395561299996030948962541222709071384817741328404116029272444803020667776616308255673228044196794368 (-2038701733338641945871/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_10 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_10_0

private theorem support_adv330B0Span2p106_10 : ∀ j, ((model_adv330B0Span2p106_10.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_10_0_valid : leaf_adv330B0Span2p106_10_0.Valid model_adv330B0Span2p106_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_10) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_10_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_10 : tree_adv330B0Span2p106_10.Valid model_adv330B0Span2p106_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_10_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_10 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_10.orders model_adv330B0Span2p106_10.signs := by
    simpa only [model_adv330B0Span2p106_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_10.orders model_adv330B0Span2p106_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_10.orders model_adv330B0Span2p106_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_10.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_10.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_10.extra.bound := by
    simp only [model_adv330B0Span2p106_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_10.signs i (model_adv330B0Span2p106_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_10 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_10 valid_adv330B0Span2p106_10

private def model_adv330B0Span2p106_11 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 10938038244674690101022706438593936145171752109336389889325335717507706188811931806710767680783105814192 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_11_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3544555320873072314873872534761805943378186312198076414808010451057230521892127782497586432278201649175342345915428409925420189417029651869069773095036737224463621818170126328755788206920995976122124412747583148740101483447620333876216448576643106 (-102062562960842062359/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_11 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p106_11_0

private theorem support_adv330B0Span2p106_11 : ∀ j, ((model_adv330B0Span2p106_11.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_11_0_valid : leaf_adv330B0Span2p106_11_0.Valid model_adv330B0Span2p106_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_11_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_11 : tree_adv330B0Span2p106_11.Valid model_adv330B0Span2p106_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_11_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_11 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_11.orders model_adv330B0Span2p106_11.signs := by
    simpa only [model_adv330B0Span2p106_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_11.orders model_adv330B0Span2p106_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_11.orders model_adv330B0Span2p106_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_11.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_11.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_11.extra.bound := by
    simp only [model_adv330B0Span2p106_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_11.signs i (model_adv330B0Span2p106_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_11 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_11 valid_adv330B0Span2p106_11

private def model_adv330B0Span2p106_12 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 846289718394848610443460024949933058119215792047401102835388228039595092411488023392694536185783571831510374520940289076658627816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_12_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3573147454198084588757957843159507594489026746343599169740202150267771954649389472333497566786856326697303911709806803731372757500515082881822062753375581768022077615300817097621997487154479107184520551656127344906969186311790840208041932304736290 (-1028858491190974448739/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_12 : ChartTree 5 0 :=
  .leaf leaf_adv330B0Span2p106_12_0

private theorem support_adv330B0Span2p106_12 : ∀ j, ((model_adv330B0Span2p106_12.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_12_0_valid : leaf_adv330B0Span2p106_12_0.Valid model_adv330B0Span2p106_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_12_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_12 : tree_adv330B0Span2p106_12.Valid model_adv330B0Span2p106_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_12_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_12 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_12.orders model_adv330B0Span2p106_12.signs := by
    simpa only [model_adv330B0Span2p106_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_12.orders model_adv330B0Span2p106_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_12.orders model_adv330B0Span2p106_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_12.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_12.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_12.extra.bound := by
    simp only [model_adv330B0Span2p106_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_12.signs i (model_adv330B0Span2p106_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_12 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_12 valid_adv330B0Span2p106_12

private def model_adv330B0Span2p106_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3328637850630293570882082229808328316149278719259040027617923701079135215983227483495715360912810749931758467431877580766895023699361932987225531406853122188286444245945269479540198188529491631158592489956439628396668636402167530019918951134187554 (-383381589331983701103/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_13 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_13_0

private theorem support_adv330B0Span2p106_13 : ∀ j, ((model_adv330B0Span2p106_13.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_13_0_valid : leaf_adv330B0Span2p106_13_0.Valid model_adv330B0Span2p106_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_13_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_13 : tree_adv330B0Span2p106_13.Valid model_adv330B0Span2p106_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_13_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_13 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_13.orders model_adv330B0Span2p106_13.signs := by
    simpa only [model_adv330B0Span2p106_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_13.orders model_adv330B0Span2p106_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_13.orders model_adv330B0Span2p106_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_13.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_13.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_13.extra.bound := by
    simp only [model_adv330B0Span2p106_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_13.signs i (model_adv330B0Span2p106_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_13 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_13 valid_adv330B0Span2p106_13

private def model_adv330B0Span2p106_14 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3320245190730053266893895518515712976988186936975974061593094730243295552933526501402740058440109922967647051096718887044367714094827418117734313864815380735867937864007318758087436049410768685392588582458862910582499057901601066780552300283596834 (-382414941389390359581/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_14 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_14_0

private theorem support_adv330B0Span2p106_14 : ∀ j, ((model_adv330B0Span2p106_14.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_14_0_valid : leaf_adv330B0Span2p106_14_0.Valid model_adv330B0Span2p106_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_14_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_14 : tree_adv330B0Span2p106_14.Valid model_adv330B0Span2p106_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_14_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_14 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_14.orders model_adv330B0Span2p106_14.signs := by
    simpa only [model_adv330B0Span2p106_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_14.orders model_adv330B0Span2p106_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_14.orders model_adv330B0Span2p106_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_14.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_14.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_14.extra.bound := by
    simp only [model_adv330B0Span2p106_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_14.signs i (model_adv330B0Span2p106_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_14 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_14 valid_adv330B0Span2p106_14

private def model_adv330B0Span2p106_15 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_15_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3406918308411655491628426843645945023657022104812693331856118117534135092643906180957217987884392589224809780003861161242824691829698564022657472142011171857150865941366134476601932590563904120697777520814729958101087312775395785150491950389919778 (-1962659237721293964807/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_15 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_15_0

private theorem support_adv330B0Span2p106_15 : ∀ j, ((model_adv330B0Span2p106_15.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_15_0_valid : leaf_adv330B0Span2p106_15_0.Valid model_adv330B0Span2p106_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_15_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_15 : tree_adv330B0Span2p106_15.Valid model_adv330B0Span2p106_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_15_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_15 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_15.orders model_adv330B0Span2p106_15.signs := by
    simpa only [model_adv330B0Span2p106_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_15.orders model_adv330B0Span2p106_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_15.orders model_adv330B0Span2p106_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_15.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_15.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_15.extra.bound := by
    simp only [model_adv330B0Span2p106_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_15.signs i (model_adv330B0Span2p106_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_15 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_15 valid_adv330B0Span2p106_15

private def model_adv330B0Span2p106_16 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 7224136124760926951724303414973930294407082874277155850714350148211254472192997312892215270291060895708 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_16_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2667786828815711984983265177711948121898041747928213325626952694138930975452337779221911970739060732615575911770349850681646671004252276340452942325468218438472605890738014015542736014999843099780180117714911203329030592789336319377529294138445824 (-32324577404091378831/7812500000000000000:ℚ) true)

private def tree_adv330B0Span2p106_16 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p106_16_0

private theorem support_adv330B0Span2p106_16 : ∀ j, ((model_adv330B0Span2p106_16.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_16_0_valid : leaf_adv330B0Span2p106_16_0.Valid model_adv330B0Span2p106_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_16_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_16 : tree_adv330B0Span2p106_16.Valid model_adv330B0Span2p106_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_16_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_16 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_16.orders model_adv330B0Span2p106_16.signs := by
    simpa only [model_adv330B0Span2p106_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_16.orders model_adv330B0Span2p106_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_16.orders model_adv330B0Span2p106_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_16.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_16.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_16.extra.bound := by
    simp only [model_adv330B0Span2p106_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_16.signs i (model_adv330B0Span2p106_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_16 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_16 valid_adv330B0Span2p106_16

private def model_adv330B0Span2p106_17 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 9012969786289806509613283650433103315490197931835877412546528682486266563669236609828017935718738146709 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_17_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2597658305194790752914794212284037134935549869804181673341183470335836962226316599033540159924496036228768395681119728166408103455816510984056241487577914946043185668591290977848288299503257980027250262000618916014556370486324371374782486070599680 (-418770843601026520077/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_17 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p106_17_0

private theorem support_adv330B0Span2p106_17 : ∀ j, ((model_adv330B0Span2p106_17.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_17_0_valid : leaf_adv330B0Span2p106_17_0.Valid model_adv330B0Span2p106_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_17_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_17 : tree_adv330B0Span2p106_17.Valid model_adv330B0Span2p106_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_17_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_17 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_17.orders model_adv330B0Span2p106_17.signs := by
    simpa only [model_adv330B0Span2p106_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_17.orders model_adv330B0Span2p106_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_17.orders model_adv330B0Span2p106_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_17.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_17.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_17.extra.bound := by
    simp only [model_adv330B0Span2p106_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_17.signs i (model_adv330B0Span2p106_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_17 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_17 valid_adv330B0Span2p106_17

private def model_adv330B0Span2p106_18 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 5321890350845293913131491565718735595913209423190118403085839942844673981366748807532681602271081358424 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_18_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3287674727247092490111935209123356571879821838126081210884179531193472463807412853560417219090598312788475474277438067045497960840506689350094890687434886547337844912524304303002554449474583381003423451453367134880210551851052936744714129998188579 (-204291705628495665213/50000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_18 : ChartTree 4 0 :=
  .leaf leaf_adv330B0Span2p106_18_0

private theorem support_adv330B0Span2p106_18 : ∀ j, ((model_adv330B0Span2p106_18.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_18_0_valid : leaf_adv330B0Span2p106_18_0.Valid model_adv330B0Span2p106_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_18_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_18 : tree_adv330B0Span2p106_18.Valid model_adv330B0Span2p106_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_18_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_18 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_18.orders model_adv330B0Span2p106_18.signs := by
    simpa only [model_adv330B0Span2p106_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_18.orders model_adv330B0Span2p106_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_18.orders model_adv330B0Span2p106_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_18.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_18.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_18.extra.bound := by
    simp only [model_adv330B0Span2p106_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_18.signs i (model_adv330B0Span2p106_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_18 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_18 valid_adv330B0Span2p106_18

private def model_adv330B0Span2p106_19 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3162308293923401731069762539456407578683223755252812484327971132170034983368698488759078991267781991647673363759565537825104659590298743567149379750170789131929712635935124144120589162705395592356692657038034449234680470769854639772403115427278891 (-1032456456458175163431/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_19 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_19_0

private theorem support_adv330B0Span2p106_19 : ∀ j, ((model_adv330B0Span2p106_19.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_19_0_valid : leaf_adv330B0Span2p106_19_0.Valid model_adv330B0Span2p106_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_19_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_19 : tree_adv330B0Span2p106_19.Valid model_adv330B0Span2p106_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_19_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_19 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_19.orders model_adv330B0Span2p106_19.signs := by
    simpa only [model_adv330B0Span2p106_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_19.orders model_adv330B0Span2p106_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_19.orders model_adv330B0Span2p106_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_19.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_19.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_19.extra.bound := by
    simp only [model_adv330B0Span2p106_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_19.signs i (model_adv330B0Span2p106_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_19 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_19 valid_adv330B0Span2p106_19

private def model_adv330B0Span2p106_20 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_20_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2746605468293215912897762745370116111416005168902906368692010195954761891838420111520916363900939578957221695078417240709858579755335040823286693003351125388635852684197302802958865268298694552463670777516991013332771318460707506750898358840684578 (-1023625668078207014703/250000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_20 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_20_0

private theorem support_adv330B0Span2p106_20 : ∀ j, ((model_adv330B0Span2p106_20.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_20_0_valid : leaf_adv330B0Span2p106_20_0.Valid model_adv330B0Span2p106_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_20_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_20 : tree_adv330B0Span2p106_20.Valid model_adv330B0Span2p106_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_20_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_20 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_20.orders model_adv330B0Span2p106_20.signs := by
    simpa only [model_adv330B0Span2p106_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_20.orders model_adv330B0Span2p106_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_20.orders model_adv330B0Span2p106_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_20.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_20.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_20.extra.bound := by
    simp only [model_adv330B0Span2p106_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_20.signs i (model_adv330B0Span2p106_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_20 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_20 valid_adv330B0Span2p106_20

private def model_adv330B0Span2p106_21 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 70064661289333648456094963536099570090662340164472929473808010362264123328116 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3240748705910357761917372767279797973500461275799082170601976526320710666575517481919932846837532989293638993145430297510369660699730840656516056907339861820005816543969420507796710744342095784223403115906374713212317896101695473464382288475758626 (-97566857533266736059/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_21 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_21_0

private theorem support_adv330B0Span2p106_21 : ∀ j, ((model_adv330B0Span2p106_21.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_21_0_valid : leaf_adv330B0Span2p106_21_0.Valid model_adv330B0Span2p106_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_21_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_21 : tree_adv330B0Span2p106_21.Valid model_adv330B0Span2p106_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_21_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_21 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_21.orders model_adv330B0Span2p106_21.signs := by
    simpa only [model_adv330B0Span2p106_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_21.orders model_adv330B0Span2p106_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_21.orders model_adv330B0Span2p106_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_21.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_21.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_21.extra.bound := by
    simp only [model_adv330B0Span2p106_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_21.signs i (model_adv330B0Span2p106_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_21 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_21 valid_adv330B0Span2p106_21

private def model_adv330B0Span2p106_22 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3172004394363680694265905488616339038745704202893017273457387526633659313244763131735907036966950425794096012410402312646616165296324422278028135932272444574835239470864958030419057328593051927813913644578952509991993080447885158026492004946411554 (-1892335544917212374967/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_22 : ChartTree 3 0 :=
  .leaf leaf_adv330B0Span2p106_22_0

private theorem support_adv330B0Span2p106_22 : ∀ j, ((model_adv330B0Span2p106_22.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_22_0_valid : leaf_adv330B0Span2p106_22_0.Valid model_adv330B0Span2p106_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_22_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_22 : tree_adv330B0Span2p106_22.Valid model_adv330B0Span2p106_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_22_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_22 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_22.orders model_adv330B0Span2p106_22.signs := by
    simpa only [model_adv330B0Span2p106_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_22.orders model_adv330B0Span2p106_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_22.orders model_adv330B0Span2p106_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_22.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_22.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_22.extra.bound := by
    simp only [model_adv330B0Span2p106_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_22.signs i (model_adv330B0Span2p106_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_22 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_22 valid_adv330B0Span2p106_22

private def model_adv330B0Span2p106_23 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2232333772055321222358108153646488818612070748551788 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_23_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 796991887193812277417059991802683335368527271421616584886313433075621176831574067887817045522260362582306732004408324833958924966997479249140472890902506235857199285878239950147841499730561919117954628677550139854723884661430173730 (-516759414288930779337/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_23 : ChartTree 2 0 :=
  .leaf leaf_adv330B0Span2p106_23_0

private theorem support_adv330B0Span2p106_23 : ∀ j, ((model_adv330B0Span2p106_23.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_23_0_valid : leaf_adv330B0Span2p106_23_0.Valid model_adv330B0Span2p106_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_23_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_23 : tree_adv330B0Span2p106_23.Valid model_adv330B0Span2p106_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_23_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_23 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_23.orders model_adv330B0Span2p106_23.signs := by
    simpa only [model_adv330B0Span2p106_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_23.orders model_adv330B0Span2p106_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_23.orders model_adv330B0Span2p106_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_23.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_23.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_23.extra.bound := by
    simp only [model_adv330B0Span2p106_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_23.signs i (model_adv330B0Span2p106_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_23 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_23 valid_adv330B0Span2p106_23

private def model_adv330B0Span2p106_24 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 21492432438448671936960120 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p106_24_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 655622861037194489302758230918504419714291716826512911029964141226635347992041380244659771764131859278260599403206964612428993127182235337218598909959309807297724586760580077033922429730030597659819877939811166708850619135879897088 (-261344775647476484379/62500000000000000000:ℚ) true)

private def tree_adv330B0Span2p106_24 : ChartTree 1 0 :=
  .leaf leaf_adv330B0Span2p106_24_0

private theorem support_adv330B0Span2p106_24 : ∀ j, ((model_adv330B0Span2p106_24.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p106_24_0_valid : leaf_adv330B0Span2p106_24_0.Valid model_adv330B0Span2p106_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p106_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p106_24_0 (by decide +kernel)

private theorem valid_adv330B0Span2p106_24 : tree_adv330B0Span2p106_24.Valid model_adv330B0Span2p106_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p106_24_0_valid

theorem middlePrimal_replay_adv330B0Span2p106_24 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p106_24.orders model_adv330B0Span2p106_24.signs := by
    simpa only [model_adv330B0Span2p106_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p106_24.orders model_adv330B0Span2p106_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p106_24.orders model_adv330B0Span2p106_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p106_24.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p106_24.extra.eval (chartPoint p X)≤model_adv330B0Span2p106_24.extra.bound := by
    simp only [model_adv330B0Span2p106_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p106_24.signs i (model_adv330B0Span2p106_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p106_24 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p106_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p106_24 valid_adv330B0Span2p106_24
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 25) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 25 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 25 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p106_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_4 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_5 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_6 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_7 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_8 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_9 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_10 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_11 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_12 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_13 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_14 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_15 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_16 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_17 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_18 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_19 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_20 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_21 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_22 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_23 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p106_24 p ha hb X h

#print axioms solution
