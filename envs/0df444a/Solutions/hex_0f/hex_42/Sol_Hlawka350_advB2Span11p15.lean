-- Prove2me | solution 1 for Hlawka350.advB2Span11p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:35:05.445179+00:00
-- url     : https://prove2.me/submissions/27fa8936-86ab-460e-bb17-4f09822d18f2

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_30_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_30_0_valid : cap_adv350B2Span11_30_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_30_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_30_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_30_1_valid : cap_adv350B2Span11_30_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_30_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_30_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_30_2_valid : cap_adv350B2Span11_30_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_30_2) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_30_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_30_3_valid : cap_adv350B2Span11_30_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_30_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_30_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_30_4_valid : cap_adv350B2Span11_30_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_30_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_30 : ChartReplay 64 20 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 14811407775758111996660064663299867263558238784578629845609859271045759239832657863263349296322881123441045135099882995099329501419797040346047965317913742812051669909735286138887191391701213683232252641427914896215015561798165577088966492719093896371383962131333351511220642830493375003878637629684596978966467912187994640377674935303753398149420853371896002622035588996614886573216906456140654231685889112130925551442741243461677153134875970723523692129283042478857564176356242450465836478492230261707130470531368839 j.val
  caps := ![cap_adv350B2Span11_30_0,cap_adv350B2Span11_30_1,cap_adv350B2Span11_30_2,cap_adv350B2Span11_30_3,cap_adv350B2Span11_30_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_30_0 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4217892069478564192922191223701898558190540149848107271086823559255749924457582907505266775457054835940000295054257669180389240225657743517904175498355368898165628084460212696262442483877233178985388671652830696363941745542920657605727312394023046 (-1214507405909826153/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_30_1 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4055949727658398990038081610456157176719440203712912275764265632662437778225320945334552542740188331081818987594189907452935413486317268182785642679771014424302082419999362628015273284281942900052946757343793094135882842696905433205777548307726464 (-233575492096774053/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_30_2 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4086970320583547932693057925202216773695544967189656629647360114142679627052750424843567448416419130213992132160178046810208568053189735502434600372805738658364806568979220533734658225106766701509177383126396835304147770815238715784499498805735558 (-294202392349449573/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_30_3 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3953534782341198930702865458415242813820994480872223196317983782983771692195495974067600247211307128705752389548274904808489552568275820558575076725217863131233758638134433743078241775717042616237645296793806968671811601287227738455715276568100994 (-22767758064397017/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_30_4 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3888862908515540417620374758896852127212791294527012362110533060454958879004524387306640848509263933377146568988872372716318052936543339649054853808057502133863906999160332311673242768288519055578930656859721704648096622618156525387137885912637568 (-279941540595301023/62500000000000000:ℚ) true)

private def tree_adv350B2Span11_30 : ChartTree 20 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B2Span11_30_0)
          (.leaf leaf_adv350B2Span11_30_1))
        (.leaf leaf_adv350B2Span11_30_2))
      (.leaf leaf_adv350B2Span11_30_3))
    (.leaf leaf_adv350B2Span11_30_4)

private theorem support_adv350B2Span11_30 : ∀ j, ((model_adv350B2Span11_30.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_30_0_valid : leaf_adv350B2Span11_30_0.Valid model_adv350B2Span11_30 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_30_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_30_1_valid : leaf_adv350B2Span11_30_1.Valid model_adv350B2Span11_30 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_30) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_30_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_30_2_valid : leaf_adv350B2Span11_30_2.Valid model_adv350B2Span11_30 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_30) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_30_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_30_3_valid : leaf_adv350B2Span11_30_3.Valid model_adv350B2Span11_30 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_30) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_30_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_30_4_valid : leaf_adv350B2Span11_30_4.Valid model_adv350B2Span11_30 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_30) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_30_4 (by decide +kernel)

private theorem valid_adv350B2Span11_30 : tree_adv350B2Span11_30.Valid model_adv350B2Span11_30 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_30_0_valid,leaf_adv350B2Span11_30_1_valid⟩,leaf_adv350B2Span11_30_2_valid⟩,leaf_adv350B2Span11_30_3_valid⟩,leaf_adv350B2Span11_30_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_30 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_30.orders model_adv350B2Span11_30.signs := by
    simpa only [model_adv350B2Span11_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_30.orders model_adv350B2Span11_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_30.orders model_adv350B2Span11_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_30.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_30_0_valid
    · exact cap_adv350B2Span11_30_1_valid
    · exact cap_adv350B2Span11_30_2_valid
    · exact cap_adv350B2Span11_30_3_valid
    · exact cap_adv350B2Span11_30_4_valid
  have hExtra : model_adv350B2Span11_30.extra.eval (chartPoint p X)≤model_adv350B2Span11_30.extra.bound := by
    simp only [model_adv350B2Span11_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_30.signs i (model_adv350B2Span11_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_30 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_30 valid_adv350B2Span11_30
private def cap_adv350B2Span11_31_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_31_1_valid : cap_adv350B2Span11_31_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_31_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_31_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_31_2_valid : cap_adv350B2Span11_31_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_31_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_31_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_31_6_valid : cap_adv350B2Span11_31_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_31_6) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_31_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_31_7_valid : cap_adv350B2Span11_31_7.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_31_7) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_31 : ChartReplay 64 71 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 34801577870373929947308290278742603469349941758826809773375131106964835747954327522495930969571102477870435342548625108473598020819153802110961647916116611126203344131348622478080286356004503776702233837853622196611872110886715037721544087180779093174620691959118979540780277660263882901134777733685189743488652645584880122468549849196665851802849837837797971194988878528319538451204541778043322371752448076493168119408197817767515032836453337254588534305863019264271080274351623124974042720303082722845437064554691960576423087533508398594357558989247546007351191862475930552558566202181738346690756724784261565349511510146918901911579581452655165763248665271634517615891036248055983376267373531356834593946480376414506292063661172350896402627211551142645721108498881747955489410223669496492365932899175553501910197875371232275605194119939829588798359409074925064039356849904756709164565291006700543538377877621788777114360082067623719844355788837622729149196870759037297611281425011791245766119587200071515382599200145671745089023456129584124243490730948328459316267311941186311704517024361544593680023021628181470818035354210317779102050761258260201854105301547695268809042899300940739074604533015980095483506647588370566257396702139098424271366566092937233479355962494180352781290379698877485880675045044926469222472379638092439358370636534525479697091961539500042754425819938343533910593695841968701398703819214202183700989767917296825158964341786507508500180463526073466354392793633530314456030582043422758786728847606449708816795615097150550750494496164518906192759307215205383079938952015768586953471611436991962821742588823347864628057009597562008715702804476177670147816597226387036391811133138338822751095064169258374750203044001308007964824613537681070404137086287547118504543765934583383544919295974828992557374549464225974151 j.val
  caps := ![cap_adv350B2Span11_30_0,cap_adv350B2Span11_31_1,cap_adv350B2Span11_31_2,cap_adv350B2Span11_30_2,cap_adv350B2Span11_30_3,cap_adv350B2Span11_30_4,cap_adv350B2Span11_31_6,cap_adv350B2Span11_31_7]
  extra := asRow 0 0

private def leaf_adv350B2Span11_31_0 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4219899428339106392291483194123218781795023188242487788458705007680598588616835610777542758701472684445962524073165964446498236364185541351811886918114134562827688836704202938397747162991778680364136901941508372716108877354610665832225884403007744 (-607542706747423341/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_1 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3883778234947292997625619190818362833617892092291380566525348949985252259490437087954942994415631392880866196554776217230380639574647413357280254335262358676987430864680460193054921269170373851306832901263607343927253171390103873356297337762373762 (-223660413870320409/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_2 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4065348346095405537058199245001331899139962491980462417501432424907028276791788857439696528776138334978455285490519978621681213630577623401362331443997592499545672693996975833648243265462466849041669551292359471301756165300471830193121274013548802 (-292645921964453109/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_3 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4086531117226645142330892425883010651032266485598193050962276785303376972068859680543444109755362722146730981027199394248302792781849050534239862474159157893578393136668788780528066778684479267392781980435159220602976140047476952584128425050898690 (-2353366207002519/500000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_4 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4180321272391159792544384680670867874891856402597676861935061881554383207012843607901308117225308190981942646886575950751738657958060140210822980218307032446122793421095165931317770667117838348546754479517486336521294655488175359369274390898147586 (-1203689194531375611/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_5 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4190952874418828084220195770314456262561964008145774574146254254748522220416406582311526021736886632068776936662998347815673670209367364115898496770455542001892399438152609685003657856601370731110135918798315084972772845546889957672718348266111238 (-1206750507919612761/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_6 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4217804395507544594230288856071959865737443907630995376628004279264224998060840835870697292490248268457333547961207038686254520839660678014239359781885008403498968011195698744439358917109404192174460894286959994798506905404336306267581453413777666 (-151810269598216899/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_7 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 4172524748609377961894024156901502562041442009299785602568760811338863067882442393241899006894639728259142572321546837868749260771238009415819858949727690203018348536299813353546060703505327337129442410940265932388232055510766642109605042255167744 (-2402888522523381179727/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_8 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3238818940858391959596010348697695978301725936722923914464869574086359632114395395011889771800727002362254554320235503120894737174242155837816392752117264026606344162528343318713442593207047858155475952030474271021618283542289727592019707054694530 (-590299272424883212923/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_9 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3813038780550890830185195665612320366200159085049197586911762167821384926289692416047549153900902169377285746438330137507009533782290486336394562506908962644390523636410059714451679254900681286547894145866293131427127908952560337411871409394548998 (-75680720783695263/15625000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_10 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3238818940858391959596010348697695978301725936722923914464869574086359632114395395011889771800727002362254554320235503120894737174242155837816392752117264026606344162528343307607066751495343845509875108940896858262401546532773083962162621727506560 (-73787408351135390769/15625000000000000000:ℚ) true)
private def leaf_adv350B2Span11_31_11 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 2322845727708257761557868905928133620471490267805171899973841030738348880223231331631281286674095768167268936151117088402873957462607544145586296540850020079801335270972788065812887784361947732478530529483984782927629863936411929995307690357555463 (-1190648626661961299001/250000000000000000000:ℚ) true)

private def tree_adv350B2Span11_31 : ChartTree 71 8 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B2Span11_31_0)
              (.leaf leaf_adv350B2Span11_31_1))
            (.leaf leaf_adv350B2Span11_31_2))
          (.leaf leaf_adv350B2Span11_31_3))
        (.leaf leaf_adv350B2Span11_31_4))
      (.leaf leaf_adv350B2Span11_31_5))
    (.split 0 false
      (.split 2 true
        (.leaf leaf_adv350B2Span11_31_6)
        (.split 0 true
          (.leaf leaf_adv350B2Span11_31_7)
          (.leaf leaf_adv350B2Span11_31_8)))
      (.split 2 true
        (.leaf leaf_adv350B2Span11_31_9)
        (.split 0 true
          (.leaf leaf_adv350B2Span11_31_10)
          (.leaf leaf_adv350B2Span11_31_11))))

private theorem support_adv350B2Span11_31 : ∀ j, ((model_adv350B2Span11_31.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_31_0_valid : leaf_adv350B2Span11_31_0.Valid model_adv350B2Span11_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B2Span11_31_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_1_valid : leaf_adv350B2Span11_31_1.Valid model_adv350B2Span11_31 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_31_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_2_valid : leaf_adv350B2Span11_31_2.Valid model_adv350B2Span11_31 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_31_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_3_valid : leaf_adv350B2Span11_31_3.Valid model_adv350B2Span11_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_31_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_4_valid : leaf_adv350B2Span11_31_4.Valid model_adv350B2Span11_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B2Span11_31_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_5_valid : leaf_adv350B2Span11_31_5.Valid model_adv350B2Span11_31 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv350B2Span11_31_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_6_valid : leaf_adv350B2Span11_31_6.Valid model_adv350B2Span11_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false) leaf_adv350B2Span11_31_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_7_valid : leaf_adv350B2Span11_31_7.Valid model_adv350B2Span11_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B2Span11_31_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_8_valid : leaf_adv350B2Span11_31_8.Valid model_adv350B2Span11_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B2Span11_31_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_9_valid : leaf_adv350B2Span11_31_9.Valid model_adv350B2Span11_31 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B2Span11_31_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_10_valid : leaf_adv350B2Span11_31_10.Valid model_adv350B2Span11_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B2Span11_31_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_31_11_valid : leaf_adv350B2Span11_31_11.Valid model_adv350B2Span11_31 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_31) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B2Span11_31_11 (by decide +kernel)

private theorem valid_adv350B2Span11_31 : tree_adv350B2Span11_31.Valid model_adv350B2Span11_31 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_31_0_valid,leaf_adv350B2Span11_31_1_valid⟩,leaf_adv350B2Span11_31_2_valid⟩,leaf_adv350B2Span11_31_3_valid⟩,leaf_adv350B2Span11_31_4_valid⟩,leaf_adv350B2Span11_31_5_valid⟩,⟨⟨leaf_adv350B2Span11_31_6_valid,⟨leaf_adv350B2Span11_31_7_valid,leaf_adv350B2Span11_31_8_valid⟩⟩,⟨leaf_adv350B2Span11_31_9_valid,⟨leaf_adv350B2Span11_31_10_valid,leaf_adv350B2Span11_31_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_31 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_31.orders model_adv350B2Span11_31.signs := by
    simpa only [model_adv350B2Span11_31,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_31.orders model_adv350B2Span11_31.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_31.orders model_adv350B2Span11_31.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_31.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_30_0_valid
    · exact cap_adv350B2Span11_31_1_valid
    · exact cap_adv350B2Span11_31_2_valid
    · exact cap_adv350B2Span11_30_2_valid
    · exact cap_adv350B2Span11_30_3_valid
    · exact cap_adv350B2Span11_30_4_valid
    · exact cap_adv350B2Span11_31_6_valid
    · exact cap_adv350B2Span11_31_7_valid
  have hExtra : model_adv350B2Span11_31.extra.eval (chartPoint p X)≤model_adv350B2Span11_31.extra.bound := by
    simp only [model_adv350B2Span11_31,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_31.signs i (model_adv350B2Span11_31.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_31 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_31,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_31 valid_adv350B2Span11_31
private def model_adv350B2Span11_32 : ChartReplay 64 35 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 702151572679761183479190833253697098314386679868164001931271070563678296100587895804039421103062664873451995748551202037412278518755827918811656010972614631956168506672307803768337145881028863110065158835960160752623958635541442430756831815968633233516794304737605117875337323319758342025529535359386579983109102585052213810645387700233388961178334425881681885233333045003487323471187668040440232850805103460132984785089102983796296748301693237792035991149833054543879728979571900730041066012133507124781416943490934648832605161441948823235478143987616536782788874629625647689257347537146329345439411417966877637077878860072263660249850040625048708827934498111126735124218801627401760445654496416789169450999488580916028698175155072065022457826078651000185415123129951854414687541997431664297765100319936295449518094465274062183352525954954418049356878297592842474877703602233841672751014427730247615503198 j.val
  caps := ![cap_adv350B2Span11_30_0,cap_adv350B2Span11_31_1,cap_adv350B2Span11_30_2,cap_adv350B2Span11_31_2,cap_adv350B2Span11_30_4,cap_adv350B2Span11_30_1,cap_adv350B2Span11_31_6,cap_adv350B2Span11_30_3]
  extra := asRow 0 0

private def leaf_adv350B2Span11_32_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4224490460463869720608089201120315694191406033640850516772359298986814682248621108024181682910707921232250730012640071417346328297058117407262270929918071348867120333742437791802741888356360780409444451690498007983392390499579711000796589146898688 (-973125885948339/200000000000000:ℚ) true)
private def leaf_adv350B2Span11_32_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3853727447418157161632117190923114842275980678765979818647250485543017382746361370025242222152265742919013610048646878400825525235122886057325396816723795754650540178227030395257738072722107669357077153584400028097178751108786381521763300951806082 (-1109649188048407491/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_32_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4081795107881829528811955543294258425159193931591619729396384103597359978288221934636320593557363934602433581338634004829985817171302047799642936853157657077342118914731977459978284782142318272621632713112681959153076642408610817498568873046233218 (-293829853633294323/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_32_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4063784019490679402963783349578562021086034121978950610288101717094535656107791909443372554994664022287614181744510105893804525096385150440820846743841230549023332182618322788633438085634545976956356473097379007737477810472837900062240556036817026 (-146266658498911599/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_32_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4223187019923829915820328842203240436542232176746146607690792174748842545149359709644123358758627793931971634437668958594805824122664866127099464354326101931668570475674663462239715725409939471274536080494219531936249274220556269336946952017674499 (-1216032046423530531/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_32_5 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4211067799504345964559675350835736131297112367224102393951384804286050976415619451386595225092735559164875477330146386180309582786599380174474171161211820935926459601147365331135705969945248698945704583554534495808093577114002237095887230021271814 (-303135603265637913/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_32_6 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 4174738190790986297303634481127307765109881323490864241253288448498328735975669790762553040823424403646634420550507855260444527830934566753694572617141515378236865514340396265484255621049124898706777348245684297468488336000915554253297933494759685 (-2404163189308430943663/500000000000000000000:ℚ) true)

private def tree_adv350B2Span11_32 : ChartTree 35 8 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 1 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_adv350B2Span11_32_0)
              (.leaf leaf_adv350B2Span11_32_1))
            (.leaf leaf_adv350B2Span11_32_2))
          (.leaf leaf_adv350B2Span11_32_3))
        (.leaf leaf_adv350B2Span11_32_4))
      (.leaf leaf_adv350B2Span11_32_5))
    (.leaf leaf_adv350B2Span11_32_6)

private theorem support_adv350B2Span11_32 : ∀ j, ((model_adv350B2Span11_32.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_32_0_valid : leaf_adv350B2Span11_32_0.Valid model_adv350B2Span11_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false) leaf_adv350B2Span11_32_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_32_1_valid : leaf_adv350B2Span11_32_1.Valid model_adv350B2Span11_32 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_32_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_32_2_valid : leaf_adv350B2Span11_32_2.Valid model_adv350B2Span11_32 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_32_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_32_3_valid : leaf_adv350B2Span11_32_3.Valid model_adv350B2Span11_32 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_32_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_32_4_valid : leaf_adv350B2Span11_32_4.Valid model_adv350B2Span11_32 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_32_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_32_5_valid : leaf_adv350B2Span11_32_5.Valid model_adv350B2Span11_32 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv350B2Span11_32_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_32_6_valid : leaf_adv350B2Span11_32_6.Valid model_adv350B2Span11_32 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_32) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_32_6 (by decide +kernel)

private theorem valid_adv350B2Span11_32 : tree_adv350B2Span11_32.Valid model_adv350B2Span11_32 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_32_0_valid,leaf_adv350B2Span11_32_1_valid⟩,leaf_adv350B2Span11_32_2_valid⟩,leaf_adv350B2Span11_32_3_valid⟩,leaf_adv350B2Span11_32_4_valid⟩,leaf_adv350B2Span11_32_5_valid⟩,leaf_adv350B2Span11_32_6_valid⟩

theorem middlePrimal_replay_adv350B2Span11_32 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_32.orders model_adv350B2Span11_32.signs := by
    simpa only [model_adv350B2Span11_32,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_32.orders model_adv350B2Span11_32.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_32.orders model_adv350B2Span11_32.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_32.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_30_0_valid
    · exact cap_adv350B2Span11_31_1_valid
    · exact cap_adv350B2Span11_30_2_valid
    · exact cap_adv350B2Span11_31_2_valid
    · exact cap_adv350B2Span11_30_4_valid
    · exact cap_adv350B2Span11_30_1_valid
    · exact cap_adv350B2Span11_31_6_valid
    · exact cap_adv350B2Span11_30_3_valid
  have hExtra : model_adv350B2Span11_32.extra.eval (chartPoint p X)≤model_adv350B2Span11_32.extra.bound := by
    simp only [model_adv350B2Span11_32,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_32.signs i (model_adv350B2Span11_32.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_32 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_32,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_32 valid_adv350B2Span11_32
private def model_adv350B2Span11_33 : ChartReplay 64 16 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 841363865203052238948858212533290949586977971710345991166496805232594920823429514468651482033666517267278617997888345482925236014788237061147275024133371702904309145815254432026014533508131003395811419863560459880542695385508150116468150315272805875119585948461857009036805710328199010128348721951966573592536896915340404439040484905756126022094673805467100769903779113665746972407125995887690621547979891707379836 j.val
  caps := ![cap_adv350B2Span11_30_0,cap_adv350B2Span11_30_1,cap_adv350B2Span11_30_2,cap_adv350B2Span11_30_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_33_0 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4223872861673956224606228651580414812587871081841917967589156014060367170695789730331917768620558524106893917833468560283160739765105220027669596191641111457776858350094674080854788322491784799488351424353604166365562957756005686311800017305596038 (-608114760894540429/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_33_1 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 4038526987353225468664703446692337534097340196882411367934019725787649854581596631480131934908445414496883456151711874162446783022325996830094934346689293028926187093318216265723307866486055805526211176724431086658518274984734507055645990045315329 (-2325721423907062766373/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_33_2 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 3965450211569578989805090168674523648839118558202054390737040600784860166311322952872285781980773246711007174090125350579033292778317605996363002633156887419847921497522668994831546619146259574367700459465139585501086516030301901682747586446434438 (-45672755010217851/10000000000000000:ℚ) true)

private def tree_adv350B2Span11_33 : ChartTree 16 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_33_0)
      (.leaf leaf_adv350B2Span11_33_1))
    (.leaf leaf_adv350B2Span11_33_2)

private theorem support_adv350B2Span11_33 : ∀ j, ((model_adv350B2Span11_33.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_33_0_valid : leaf_adv350B2Span11_33_0.Valid model_adv350B2Span11_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_33_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_33_1_valid : leaf_adv350B2Span11_33_1.Valid model_adv350B2Span11_33 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_33) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_33_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_33_2_valid : leaf_adv350B2Span11_33_2.Valid model_adv350B2Span11_33 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_33) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_33_2 (by decide +kernel)

private theorem valid_adv350B2Span11_33 : tree_adv350B2Span11_33.Valid model_adv350B2Span11_33 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_33_0_valid,leaf_adv350B2Span11_33_1_valid⟩,leaf_adv350B2Span11_33_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_33 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_33.orders model_adv350B2Span11_33.signs := by
    simpa only [model_adv350B2Span11_33,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_33.orders model_adv350B2Span11_33.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_33.orders model_adv350B2Span11_33.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_33.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_30_0_valid
    · exact cap_adv350B2Span11_30_1_valid
    · exact cap_adv350B2Span11_30_2_valid
    · exact cap_adv350B2Span11_30_4_valid
  have hExtra : model_adv350B2Span11_33.extra.eval (chartPoint p X)≤model_adv350B2Span11_33.extra.bound := by
    simp only [model_adv350B2Span11_33,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_33.signs i (model_adv350B2Span11_33.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_33 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_33,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_33 valid_adv350B2Span11_33
private def model_adv350B2Span11_34 : ChartReplay 64 18 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 4774117002259618452013100687002483407819756569862756958798415375935202251536184905037753272013575443451412711520467037271259528926557583675743528748357197268211729581334891491546811165020298601479246845547473423905533485986354093385642168798803289901683417919806966761903297730850577739946796545805975779128943124218971803795282769004261215515986953509011247214623093853887793655632680429549434796753037720616728434537776659636034501435739561898371390664516600242258 j.val
  caps := ![cap_adv350B2Span11_31_2,cap_adv350B2Span11_30_0,cap_adv350B2Span11_31_6,cap_adv350B2Span11_30_2,cap_adv350B2Span11_30_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_34_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4225507488946472655701694518018734322866787509029468843022911855323867619176086805274787848480396647484837255495687542002786921012206750988577297594941980147233076637946058843626646064726319388258555698832118506980069338355481695515056319928074496 (-6083501033012547/1250000000000000:ℚ) true)
private def leaf_adv350B2Span11_34_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3835308750597865817065092891732356859501195719161395043482136214086544690741425529415400258818990325205792448416876176503335393169457756194259267478372193306373617719435947675458674608128403854655312522549719486179815501241489728238528974364053632 (-138043210938470048229/31250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_34_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4056918621411814033349257704880320376797151515769096682003549480958565564732938968651366377346878120230001724585999030062840203467766619121290263389572756157100682527667507361977462528516967837407391388233756689015944969836329675697245524244234372 (-233631286304910819/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_34_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3877794603636381975067910414782178288027173149886517013056447745574976609687676775781071066426257158769405286015275271368683172361342883306866478886807692055413469229014887989644147551054622752887696439634635837814510101304005927853145462468632710 (-1116579165017849103/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_34 : ChartTree 18 5 :=
  .split 1 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350B2Span11_34_0)
        (.leaf leaf_adv350B2Span11_34_1))
      (.leaf leaf_adv350B2Span11_34_2))
    (.leaf leaf_adv350B2Span11_34_3)

private theorem support_adv350B2Span11_34 : ∀ j, ((model_adv350B2Span11_34.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_34_0_valid : leaf_adv350B2Span11_34_0.Valid model_adv350B2Span11_34 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_34) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B2Span11_34_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_34_1_valid : leaf_adv350B2Span11_34_1.Valid model_adv350B2Span11_34 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_34) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_34_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_34_2_valid : leaf_adv350B2Span11_34_2.Valid model_adv350B2Span11_34 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_34) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_34_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_34_3_valid : leaf_adv350B2Span11_34_3.Valid model_adv350B2Span11_34 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_34) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_34_3 (by decide +kernel)

private theorem valid_adv350B2Span11_34 : tree_adv350B2Span11_34.Valid model_adv350B2Span11_34 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B2Span11_34_0_valid,leaf_adv350B2Span11_34_1_valid⟩,leaf_adv350B2Span11_34_2_valid⟩,leaf_adv350B2Span11_34_3_valid⟩

theorem middlePrimal_replay_adv350B2Span11_34 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_34.orders model_adv350B2Span11_34.signs := by
    simpa only [model_adv350B2Span11_34,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_34.orders model_adv350B2Span11_34.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_34.orders model_adv350B2Span11_34.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_34.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_31_2_valid
    · exact cap_adv350B2Span11_30_0_valid
    · exact cap_adv350B2Span11_31_6_valid
    · exact cap_adv350B2Span11_30_2_valid
    · exact cap_adv350B2Span11_30_4_valid
  have hExtra : model_adv350B2Span11_34.extra.eval (chartPoint p X)≤model_adv350B2Span11_34.extra.bound := by
    simp only [model_adv350B2Span11_34,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_34.signs i (model_adv350B2Span11_34.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_34 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_34,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_34 valid_adv350B2Span11_34
private def model_adv350B2Span11_35 : ChartReplay 64 29 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1212393275305674976787186814659359322978999965115478458389430507274728545029461718130007198914241368658834104470485576447523620972268426992719964763508046574990887147643140519025315722542540361809663957918197805064081459861943910718952706288654686603742718740333400891613518059299719883635007546618322173637096384573588858793790956997762508442820831062572460256682434580397263051344657320864742066464427684723357640026983973461795566523952285647782936770355193434738385989276415037008625360919249189483006165944530181740106873981370332789391926977968465174983915165593826071916425064389746186107697035237553329244227931535258364269208064335906799236428375443026523340177560453554104627235747447231466035804392635690332672576131440937026592314166389160 j.val
  caps := ![cap_adv350B2Span11_30_1,cap_adv350B2Span11_30_0,cap_adv350B2Span11_30_2,cap_adv350B2Span11_30_3,cap_adv350B2Span11_30_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_35_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4224623404001625636010399994450160709250167211215280242905576043143424932099535505938823504390556018101173746650681456584879709024393235521792703158656994196780356855255687399148177531623196482127496365823844981158329438694294901600298129528500480 (-2432891337926128398153/500000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_35_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4079317914473083311491977143267126366406456322795312461612160765714841974045627066036575691900042379777495015021912952758238692373210653429561185042750802159367363075513927532918335328494162018248985434371278205419329903952348646225906797091516546 (-23492122354074933/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_35_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4077928310684043417920442110340008790606697299440229831461912421105448280881513121387751353020890110462296584082431505746505807182599556257738189350191090411725554969459692767638953199970316750276359162498101457735014597272653263562387686596100224 (-119403793267177287039/25000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_35_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4108847164295228603426823792681752299983500563374996310752101198674042221123504961851579735445520313099692812039390125402040449133504109129335208316723777104670805436424102499657134465452503919067199732829012221150545510175589759298899036913655938 (-1183108818851712177/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_35_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 4178808831273739832314540083679405919960579352079311735346873611809840907284427187103462872739777741651326743639809732694012496322320685918107760238580814016660208207062199852642799522184691648032439447033328941930394333405650456725688495156162690 (-48130149526179657/10000000000000000:ℚ) true)

private def tree_adv350B2Span11_35 : ChartTree 29 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B2Span11_35_0)
          (.leaf leaf_adv350B2Span11_35_1))
        (.leaf leaf_adv350B2Span11_35_2))
      (.leaf leaf_adv350B2Span11_35_3))
    (.leaf leaf_adv350B2Span11_35_4)

private theorem support_adv350B2Span11_35 : ∀ j, ((model_adv350B2Span11_35.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_35_0_valid : leaf_adv350B2Span11_35_0.Valid model_adv350B2Span11_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B2Span11_35_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_35_1_valid : leaf_adv350B2Span11_35_1.Valid model_adv350B2Span11_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B2Span11_35_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_35_2_valid : leaf_adv350B2Span11_35_2.Valid model_adv350B2Span11_35 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_35) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_35_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_35_3_valid : leaf_adv350B2Span11_35_3.Valid model_adv350B2Span11_35 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_35) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_35_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_35_4_valid : leaf_adv350B2Span11_35_4.Valid model_adv350B2Span11_35 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_35) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_35_4 (by decide +kernel)

private theorem valid_adv350B2Span11_35 : tree_adv350B2Span11_35.Valid model_adv350B2Span11_35 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_35_0_valid,leaf_adv350B2Span11_35_1_valid⟩,leaf_adv350B2Span11_35_2_valid⟩,leaf_adv350B2Span11_35_3_valid⟩,leaf_adv350B2Span11_35_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_35 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_35.orders model_adv350B2Span11_35.signs := by
    simpa only [model_adv350B2Span11_35,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_35.orders model_adv350B2Span11_35.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_35.orders model_adv350B2Span11_35.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_35.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_30_1_valid
    · exact cap_adv350B2Span11_30_0_valid
    · exact cap_adv350B2Span11_30_2_valid
    · exact cap_adv350B2Span11_30_3_valid
    · exact cap_adv350B2Span11_30_4_valid
  have hExtra : model_adv350B2Span11_35.extra.eval (chartPoint p X)≤model_adv350B2Span11_35.extra.bound := by
    simp only [model_adv350B2Span11_35,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_35.signs i (model_adv350B2Span11_35.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_35 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_35,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_35 valid_adv350B2Span11_35
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_30 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_31 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_32 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_33 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_34 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_35 p ha hb X h

#print axioms solution
