-- Prove2me | solution 1 for Hlawka350.advB4Span17p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:29:24.843817+00:00
-- url     : https://prove2.me/submissions/a75a9d94-b747-4a1c-8c0f-8c9ac99e8407

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_35_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_35_0_valid : cap_adv350B4Span17_35_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_35_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_35_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_35_1_valid : cap_adv350B4Span17_35_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_35_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_35_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_35_2_valid : cap_adv350B4Span17_35_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_35_2) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_35_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_35_3_valid : cap_adv350B4Span17_35_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_35_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_35_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_35_4_valid : cap_adv350B4Span17_35_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_35_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_35 : ChartReplay 64 34 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 8005965190713986420370128886446783825296727790443725399477992353110480490118452403938201972582362042600684799502684976586948267893524573000160796219435845976223357587039116090407851154445444291211561150099794634948439887506513491847279189399133966255560817037927902322810439085514190219303602764808655026725170941488442246083357930982038892192455639707453252887094874192433221274755019959716430220643466450952448161358044760102116627111625811742579974244444508345825144263828435645997619024750804742686097807895597248322489993291643625846501195060660151592506314780321720596917983693813133347815771701726207242440968998822307794001524171924800196120098554265554219623449171798713663535801445337452541237662652226249035305300297518330421709340526558762289819617473555727026839924135530399329371622337196401401195129819637928039006581750443494123873196098290537516765610367874189320 j.val
  caps := ![cap_adv350B4Span17_35_0,cap_adv350B4Span17_35_1,cap_adv350B4Span17_35_2,cap_adv350B4Span17_35_3,cap_adv350B4Span17_35_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_35_0 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 4418044504269887545097066734689443785271834774258871488560543434744248014452250466110932854349298181427511207642312040765446360282976119864681117213018469802148078830425183210377592781616527328498052867580308315539560300103207257683982550906601602 (-2544279337836057339/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_35_1 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 4279088214734152531435951901497416753513354603427618175609665923605366555321642847979699392311243412097302975769744427384045401271162457248318519346314676831274541423342751548755318244540599829854256837918903798465768657014711061936678530933465218 (-616064162641292841/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_35_2 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 4140903226930396704251725058501043518061683114517045577030971457661404321929754955254719566577907172725263707449995506930173568973708209708721707684045802868862235038533522553768721107280328680526482399252826946072833719693895769923036849724670080 (-250232967983584876473/50000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_35_3 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 4286496014112042808510386800909390382106324006888228292868826692657527652157143589389784285011921015558261857968015085868592681335082577061815779604773020525621345532491505898286305736148602633101931214529780607655215676195776819247045324047536256 (-2468522717827105683/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_35_4 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 4387268335748792946531736084948658015501029489259307773985995559522935565416548523485492746647130031802712613581610515466238519100124377465042604742804768101645029670008589027412192343967868111187110410852718586732786517220189961002029625250279554 (-50531117199789417/10000000000000000:ℚ) true)

private def tree_adv350B4Span17_35 : ChartTree 34 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_adv350B4Span17_35_0)
          (.leaf leaf_adv350B4Span17_35_1))
        (.leaf leaf_adv350B4Span17_35_2))
      (.leaf leaf_adv350B4Span17_35_3))
    (.leaf leaf_adv350B4Span17_35_4)

private theorem support_adv350B4Span17_35 : ∀ j, ((model_adv350B4Span17_35.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_35_0_valid : leaf_adv350B4Span17_35_0.Valid model_adv350B4Span17_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv350B4Span17_35_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_35_1_valid : leaf_adv350B4Span17_35_1.Valid model_adv350B4Span17_35 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_35) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_35_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_35_2_valid : leaf_adv350B4Span17_35_2.Valid model_adv350B4Span17_35 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_35) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_35_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_35_3_valid : leaf_adv350B4Span17_35_3.Valid model_adv350B4Span17_35 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_35) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_35_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_35_4_valid : leaf_adv350B4Span17_35_4.Valid model_adv350B4Span17_35 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_35) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_35_4 (by decide +kernel)

private theorem valid_adv350B4Span17_35 : tree_adv350B4Span17_35.Valid model_adv350B4Span17_35 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_35_0_valid,leaf_adv350B4Span17_35_1_valid⟩,leaf_adv350B4Span17_35_2_valid⟩,leaf_adv350B4Span17_35_3_valid⟩,leaf_adv350B4Span17_35_4_valid⟩

theorem middlePrimal_replay_adv350B4Span17_35 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_35.orders model_adv350B4Span17_35.signs := by
    simpa only [model_adv350B4Span17_35,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_35.orders model_adv350B4Span17_35.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_35.orders model_adv350B4Span17_35.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_35.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_35_0_valid
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_35_2_valid
    · exact cap_adv350B4Span17_35_3_valid
    · exact cap_adv350B4Span17_35_4_valid
  have hExtra : model_adv350B4Span17_35.extra.eval (chartPoint p X)≤model_adv350B4Span17_35.extra.bound := by
    simp only [model_adv350B4Span17_35,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_35.signs i (model_adv350B4Span17_35.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_35 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_35,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_35 valid_adv350B4Span17_35
private def cap_adv350B4Span17_36_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(127741/20000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_1_valid : cap_adv350B4Span17_36_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(127741/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_2_valid : cap_adv350B4Span17_36_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(7456141/100000000:ℚ),(4030653/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_3_valid : cap_adv350B4Span17_36_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_3) (p:=(37/10:ℚ)) (caps:=![⟨(2960383919/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2960383919/500000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(307173878493/312500000000:ℚ),(4030653/100000000:ℚ),(7456141/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_5_valid : cap_adv350B4Span17_36_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_5) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_6_valid : cap_adv350B4Span17_36_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_6) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_7_valid : cap_adv350B4Span17_36_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_7) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_9_valid : cap_adv350B4Span17_36_9.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_9) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_36_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_36_10_valid : cap_adv350B4Span17_36_10.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_36_10) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_36 : ChartReplay 64 86 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 1430933923181143108808519658872834076603451306866854901354648014364782278991179418021151335205817038285536383101149921906556267884803615973618203599994994482555540110974382219462658279068235503859972602032929275914193959266988094586046684977006370222669993400243576307372028454589594249304599975745488401417058392556981601015403159559485798611867288466748255354334399468503111234935013154141771374457593503516110560906124697648981701207020378110483285450682806508175197840817365995853104192886602104139337886338057702152446535937496240293984033736714917370458212966512819745191047343411201215455350700205681471107085107035075803070115107910642389790922533197725101683683333982245233841361270600927618495954124633739844121799229577383973453330608678894015526639522808796883280521421330568303885386972522184409471723445185751441557289475987113192362238567592480769153527023676882277086620867336855664188447951164080302889547865002977075127987901175024727816233832390436594702543343269148407058771905887976452181915347435959728639713742487471563854819593867155097707381992035423124397582140801501025434136981809605642579196859755887601322597113124708776418812590188018245789905173603188357892659140907280543530259319401545494953340833080388800329915626461644464582232821963059079998815811049000627446067761205551079195507664280085559511107897033048095969113362006053985431830974344632668272949718626958958551484363080867234060492188812387614421600784413516870859175582797342670872943587097844651988841214863484025374925946021308456989732901374524522202733330743684027425390568621091905713917513704494173383300327461181605081637629851414550414799504568911462518923618461460125034149784734670280498365798425002525220260816371617713002622750219952166771505285351198700321731002313360256223528045304462970636838710306718303260136661234760631319442590363566797514913433262162138525654991882744476083545095356429083658672478914090402951255717500859367200319837201053125041655152598870587331511210752104158737536141091787602229311025364939921485686809486480607509316802752953663745818099366415253930274761699540013513973822997171334135258926897198521326704535908140802943001268596190294387620808847651519095419484927245891102941230672180 j.val
  caps := ![cap_adv350B4Span17_35_0,cap_adv350B4Span17_36_1,cap_adv350B4Span17_36_2,cap_adv350B4Span17_36_3,cap_adv350B4Span17_35_1,cap_adv350B4Span17_36_5,cap_adv350B4Span17_36_6,cap_adv350B4Span17_36_7,cap_adv350B4Span17_35_2,cap_adv350B4Span17_36_9,cap_adv350B4Span17_36_10]
  extra := asRow 0 0

private def leaf_adv350B4Span17_36_0 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4425347725218293284228907792759436929453876823392457926972976712739592361085183526268104956332009992575508386248108300606195201275307731857599653690791802678473573408447440632038993073739588184340667687821366783342376025354423854536962254287372544 (-318560645364291431397/62500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_1 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4385452786490922113737349452657703862981593240805835724435299062495396334614742431889381875814378214288402138917025513592415076949335647698358190566504936180909486213216878456918083347567525570392356572432830954896050063207796902682327517140516992 (-252551030551812243/50000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_2 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4387227520207323009804321685202710713617161684644402028838175370406336255928217261935094168373569978344871889209395207863709259765750716273837804802692525518060229353341778378904028711849053749461700565777738235808218889639250116940747657716932738 (-2526532377163743483/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_3 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4218293947582802276872436655768567947927187790851951408841107037408183168493303513525013540118629533172356985475035870429803131377725618051637316489934945538120261579691626557846292640178879902560390490702476173207053212646174148404839287338836098 (-2429246276312904333/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_4 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4340639119195115845612873458838920100970736191881958259024825425662840868507120878030559697339292572138563149244974598453031405911736599542728731827843960631695748223930266462108165415504736005649449393151052518176713338919837145243091240677957760 (-2499702843762474033/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_5 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4359041015744667125614269997974908763824388014046002943996061932125458482619491223916249913477841756301030723236339200121062549057095754176675332145669411331987067741541278389993520078541848184563689245544480985313252656298503358552977365171875970 (-2510300167971968967/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_6 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4101810846252658255618858864325677465320072696023830559789570858220236308403869922336766207843856123839875442792098436532129885582312729552586812261559200217511426581078496168006551987348137653585647514274591336102847606682489450143334056980471938 (-2449783252462737681/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_7 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 3559077058149041170689035318130180508193299851743592350705237236552354776029811996937016569561652434392618759919305566801057468376918965620167085774682888748489556546662553303348682398334556482240758553730090236292049921181844451312654060671529216 (-488255059960151950959/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_8 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 4359771944733009059911759519176382732037509428357753861833790042476282955576621493561710588005624124800574151988586191096252128519822828372575460136932546700679367379261816825092047841860756647233959501741445622504362873343687157367651917342802048 (-1255360560268215183/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_9 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 3828825539143116314565512583083521324716784138531018608167401203184942611696892418280539737725381998128010508497852221900101697173828152855671862672815303842661749858915065696648284475081050049186898249625720830470423421724512087729412942772470281 (-636429215692841541/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_10 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 3736780788850270187430606715683074312027910399932810174370538344781297094790742617937350894215817776760716888378321829018181377716088963529698071141995897571152100540214407882592125530757179992401600101728064597624654914905928890293810963168112770 (-50925403351943331/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_11 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 3427527291691559727502586503171581371367507218898733655369106281802847375334761624370495864498625237655341200298837464031412514017715477676721111793396305739020051998985392956402194386909553255056364707057691050477818413352821255712419551824298240 (-613343217083536232253/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_36_12 : ReplayLeaf 86 11 := (decodeReplayLeaf 16 2509840320691381058802189484940721682236949436473017349729588980929976488783364583652345679123552757591260283761197482631310960949969634925726231420359499488993239737950722298161350082194865029476829371466672720734322458745863960078153228086313481 (-61920382817907551901/12500000000000000000:ℚ) true)

private def tree_adv350B4Span17_36 : ChartTree 86 11 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 2 true
            (.split 1 false
              (.leaf leaf_adv350B4Span17_36_0)
              (.leaf leaf_adv350B4Span17_36_1))
            (.leaf leaf_adv350B4Span17_36_2))
          (.leaf leaf_adv350B4Span17_36_3))
        (.leaf leaf_adv350B4Span17_36_4))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_36_5)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_36_6)
          (.leaf leaf_adv350B4Span17_36_7))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B4Span17_36_8)
        (.leaf leaf_adv350B4Span17_36_9))
      (.split 2 true
        (.leaf leaf_adv350B4Span17_36_10)
        (.split 1 true
          (.leaf leaf_adv350B4Span17_36_11)
          (.leaf leaf_adv350B4Span17_36_12))))

private theorem support_adv350B4Span17_36 : ∀ j, ((model_adv350B4Span17_36.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_36_0_valid : leaf_adv350B4Span17_36_0.Valid model_adv350B4Span17_36 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B4Span17_36_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_1_valid : leaf_adv350B4Span17_36_1.Valid model_adv350B4Span17_36 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_36_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_2_valid : leaf_adv350B4Span17_36_2.Valid model_adv350B4Span17_36 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 2 true true) leaf_adv350B4Span17_36_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_3_valid : leaf_adv350B4Span17_36_3.Valid model_adv350B4Span17_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_36_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_4_valid : leaf_adv350B4Span17_36_4.Valid model_adv350B4Span17_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_36_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_5_valid : leaf_adv350B4Span17_36_5.Valid model_adv350B4Span17_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B4Span17_36_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_6_valid : leaf_adv350B4Span17_36_6.Valid model_adv350B4Span17_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_36_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_7_valid : leaf_adv350B4Span17_36_7.Valid model_adv350B4Span17_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_36_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_8_valid : leaf_adv350B4Span17_36_8.Valid model_adv350B4Span17_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B4Span17_36_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_9_valid : leaf_adv350B4Span17_36_9.Valid model_adv350B4Span17_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_36_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_10_valid : leaf_adv350B4Span17_36_10.Valid model_adv350B4Span17_36 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350B4Span17_36_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_11_valid : leaf_adv350B4Span17_36_11.Valid model_adv350B4Span17_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_36_11 (by decide +kernel)
private theorem leaf_adv350B4Span17_36_12_valid : leaf_adv350B4Span17_36_12.Valid model_adv350B4Span17_36 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_36) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_36_12 (by decide +kernel)

private theorem valid_adv350B4Span17_36 : tree_adv350B4Span17_36.Valid model_adv350B4Span17_36 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B4Span17_36_0_valid,leaf_adv350B4Span17_36_1_valid⟩,leaf_adv350B4Span17_36_2_valid⟩,leaf_adv350B4Span17_36_3_valid⟩,leaf_adv350B4Span17_36_4_valid⟩,⟨leaf_adv350B4Span17_36_5_valid,⟨leaf_adv350B4Span17_36_6_valid,leaf_adv350B4Span17_36_7_valid⟩⟩⟩,⟨⟨leaf_adv350B4Span17_36_8_valid,leaf_adv350B4Span17_36_9_valid⟩,⟨leaf_adv350B4Span17_36_10_valid,⟨leaf_adv350B4Span17_36_11_valid,leaf_adv350B4Span17_36_12_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_36 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_36.orders model_adv350B4Span17_36.signs := by
    simpa only [model_adv350B4Span17_36,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_36.orders model_adv350B4Span17_36.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_36.orders model_adv350B4Span17_36.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_36.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_35_0_valid
    · exact cap_adv350B4Span17_36_1_valid
    · exact cap_adv350B4Span17_36_2_valid
    · exact cap_adv350B4Span17_36_3_valid
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_36_5_valid
    · exact cap_adv350B4Span17_36_6_valid
    · exact cap_adv350B4Span17_36_7_valid
    · exact cap_adv350B4Span17_35_2_valid
    · exact cap_adv350B4Span17_36_9_valid
    · exact cap_adv350B4Span17_36_10_valid
  have hExtra : model_adv350B4Span17_36.extra.eval (chartPoint p X)≤model_adv350B4Span17_36.extra.bound := by
    simp only [model_adv350B4Span17_36,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_36.signs i (model_adv350B4Span17_36.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_36 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_36,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_36 valid_adv350B4Span17_36
private def model_adv350B4Span17_37 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 2347855360726238086466776406745726050592591953814121835147296034025759014917783149657561584261341536035408601054741996184668801546389765364332812482521679536081641932685299252378607151954795998343903212988801664219161639380981518935968715685871935184437167081998266975722038203684954306596281792076867517182978616247511076311476861109882265409119969741401160937419092062631725838727799554676048970774405264648552641621416823837567569780460193899765889054599410519447 j.val
  caps := ![cap_adv350B4Span17_35_1,cap_adv350B4Span17_35_0,cap_adv350B4Span17_35_2,cap_adv350B4Span17_35_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_37_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4410818278050636572533269832076387503077277354091173668929329369113240691938478391274282549298253131298259868858485520748664787915646695873330458885599722109232722150552802663530889827146374223779008932767360715854008861242662211333375119123972608 (-2540117866257093999/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_37_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4221253790629991562212688183872255710369724026411258482544693754149799650881203200450675172861687082988784690628684858670365224547272875896751150830231237369611517605603930298020151381924373688798257536331918552822824078161409699386039338981941378 (-2430950790306532149/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_37_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4245803804862109431646895620662635423302501974271728188598119184159589652435855670738005767579564458754070030814489637103617207943752175291065089077808706026622026546472573185444212617869465653240484034775095382256831875853631189295656407266066562 (-2445088716305245647099/500000000000000000000:ℚ) true)

private def tree_adv350B4Span17_37 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_37_0)
      (.leaf leaf_adv350B4Span17_37_1))
    (.leaf leaf_adv350B4Span17_37_2)

private theorem support_adv350B4Span17_37 : ∀ j, ((model_adv350B4Span17_37.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_37_0_valid : leaf_adv350B4Span17_37_0.Valid model_adv350B4Span17_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_37_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_37_1_valid : leaf_adv350B4Span17_37_1.Valid model_adv350B4Span17_37 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_37) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_37_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_37_2_valid : leaf_adv350B4Span17_37_2.Valid model_adv350B4Span17_37 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_37) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_37_2 (by decide +kernel)

private theorem valid_adv350B4Span17_37 : tree_adv350B4Span17_37.Valid model_adv350B4Span17_37 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_37_0_valid,leaf_adv350B4Span17_37_1_valid⟩,leaf_adv350B4Span17_37_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_37 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_37.orders model_adv350B4Span17_37.signs := by
    simpa only [model_adv350B4Span17_37,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_37.orders model_adv350B4Span17_37.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_37.orders model_adv350B4Span17_37.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_37.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_35_0_valid
    · exact cap_adv350B4Span17_35_2_valid
    · exact cap_adv350B4Span17_35_4_valid
  have hExtra : model_adv350B4Span17_37.extra.eval (chartPoint p X)≤model_adv350B4Span17_37.extra.bound := by
    simp only [model_adv350B4Span17_37,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_37.signs i (model_adv350B4Span17_37.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_37 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_37,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_37 valid_adv350B4Span17_37
private def model_adv350B4Span17_38 : ChartReplay 64 20 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 9300037888622283464844310676173367547967307576286391055656744473103428161028266500039713585004882930253498946834450349848579000264409020354541180868097313725529467609309769067226435574263189720921125217464465032423738544681403483887320981858421225745276420221066133073972339917928251806900159413285487914803830230600254745992294280768258545120831600095488740041524850215384032862695966708041586168349093464335674107349070454198284892334357492859747690476262943302739594659826917913852161507681837813774142232755963544 j.val
  caps := ![cap_adv350B4Span17_35_1,cap_adv350B4Span17_36_7,cap_adv350B4Span17_36_6,cap_adv350B4Span17_35_0,cap_adv350B4Span17_36_10]
  extra := asRow 0 0

private def leaf_adv350B4Span17_38_0 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4424054104371383504019044040197707046072144799196134970127310763993511389466806052008029594649758734651939153391852425629536632050970106365975099266289750192288410868452882025302193753584502802429178090366144661886333652356265008933002531771154944 (-2547740174417926551/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_38_1 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4174190345683303306944826158940500077522095887578420956735878289118433042050025267164927097638426806381334134364663652874141622155428735792373741078461758229387515730525143579677817809649449962836888601028474340608362976990871953030287956989059206 (-480769548164989527/100000000000000000:ℚ) true)
private def leaf_adv350B4Span17_38_2 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4180851301397779973385259912696921024342150063653627158740863645714524035512409020252449807694756813167398867715408036368061542481655848656030932481646800797793991643349846834306221346669425710361748883449392105962033100612175528287992044954566784 (-601920914048114529/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_38_3 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 4344563792674424089359297957439078785596350522526827911375036984351440918881345530257987913221205455520584330350324069204478864119758746662897842841170315494513156935379519952845504721452968954466585984870479296845662401275655073492844104908886144 (-2501962974674178297/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_38 : ChartTree 20 5 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B4Span17_38_0)
        (.leaf leaf_adv350B4Span17_38_1))
      (.leaf leaf_adv350B4Span17_38_2))
    (.leaf leaf_adv350B4Span17_38_3)

private theorem support_adv350B4Span17_38 : ∀ j, ((model_adv350B4Span17_38.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_38_0_valid : leaf_adv350B4Span17_38_0.Valid model_adv350B4Span17_38 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv350B4Span17_38_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_38_1_valid : leaf_adv350B4Span17_38_1.Valid model_adv350B4Span17_38 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_38) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_38_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_38_2_valid : leaf_adv350B4Span17_38_2.Valid model_adv350B4Span17_38 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_38) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv350B4Span17_38_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_38_3_valid : leaf_adv350B4Span17_38_3.Valid model_adv350B4Span17_38 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_38) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B4Span17_38_3 (by decide +kernel)

private theorem valid_adv350B4Span17_38 : tree_adv350B4Span17_38.Valid model_adv350B4Span17_38 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_38_0_valid,leaf_adv350B4Span17_38_1_valid⟩,leaf_adv350B4Span17_38_2_valid⟩,leaf_adv350B4Span17_38_3_valid⟩

theorem middlePrimal_replay_adv350B4Span17_38 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_38.orders model_adv350B4Span17_38.signs := by
    simpa only [model_adv350B4Span17_38,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_38.orders model_adv350B4Span17_38.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_38.orders model_adv350B4Span17_38.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_38.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_36_7_valid
    · exact cap_adv350B4Span17_36_6_valid
    · exact cap_adv350B4Span17_35_0_valid
    · exact cap_adv350B4Span17_36_10_valid
  have hExtra : model_adv350B4Span17_38.extra.eval (chartPoint p X)≤model_adv350B4Span17_38.extra.bound := by
    simp only [model_adv350B4Span17_38,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_38.signs i (model_adv350B4Span17_38.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_38 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_38,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_38 valid_adv350B4Span17_38
private def model_adv350B4Span17_39 : ChartReplay 64 58 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 9932395004597601159662286089582916223510483675649834916796978229727176097022508077756073200551873204924826687137155468293562441285662944247618970862634943442956996298831099038649477097872577833548957373262681817415248908084181380830097297723832180289123560035431199604382185131408469909870441965191447165746603063463757468204572154823623650230921290249478465816344810835967982168883287823867440988035841079456996277455358073625748226452008359372636187053305867239186535595903005299640602437774884680553696946175569905412658941135785254673997918391676018011871662590039847128344054292476662392568733410825121637094059382107469552079903634341663106859338282627999778485368846288483325103818393368662124932182938008406036383130690747262624877860196823497228825755281843224979954226901893244134784042738434097849965131772909057448710241105772393803022521734046965500249462543175113419764340251162035361993136236592475372375347667604714739075752726866163371423360977140999356415210021640362054743871548234399037043187154212139159605574204871892672533530298622497793113996743629450072226276873928753542376719279624296945356534637445666720322908674623708730502509348815362514520958328158543102320143979682644995230904312116889627525420934959344930085347163658575710856728182319087668670238699300112581639694957370694728775161433845755554609967462620618105087375765179919916377300023556071939163489350794897074419343820364827389941273560827364747936090114556301929617081655509816066989904368910051425821686380 j.val
  caps := ![cap_adv350B4Span17_35_3,cap_adv350B4Span17_35_1,cap_adv350B4Span17_35_2,cap_adv350B4Span17_36_6,cap_adv350B4Span17_35_4,cap_adv350B4Span17_36_7,cap_adv350B4Span17_36_9]
  extra := asRow 0 0

private def leaf_adv350B4Span17_39_0 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4406648763416370145949645622651529547163915066184891612509180363246351647696532630788812854155813614994718381403977553507527044765956583983781234206035913936600478196073523075060271605804255457187924037441913846199343085619776419000438549762965760 (-2537716677171268347/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_1 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4228982149592355987993038733364897168230589869517878381900571482931543985561239416119579696195039364794869080709872041068003714459710998282522258011223554960191031729531552162920185799740472571831045795354952239366511364490979754897447132596437248 (-1217700708709761567/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_2 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4267832606371451361621668613745562355871369179073457137382037766838836403187275648352240251603038997713572208192615363434920115159766893862784867801350122031323471473278226698971603575928819372651135725429715312667181732833294932799873990799819008 (-2457774734751132933/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_3 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4355411063293905711599519769440266671719571891932633990501150483032196723326431123143819236097500187503159332811765137770415252297626951394926140587268535793263069189045810938640590422061943844526231819088699777303702169140597416598068036211212544 (-2508209749281115917/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_4 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4376102641393211367011637903501148630103392532974547179447623060345921312745686973891166149279830673659602623964361675199341601808254439113648807222761252220556268423190570620834002958154874080663417095085175508518146800799614816603979553500725508 (-1260062847324618483/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_5 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4380317399547280633749852195515035844584486176979091188388610595610537283362529498236817757417062175264361522650437153690510133356305672523595513574348315890057835195189464185583695886638308030509181166235853309307652305233701686234440640913137803 (-630638237854307590893/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_6 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 4355106626759954386602189431682041516863871719333352381595525018555363485364465588090289687120838385798600894432287076623769349118369454312526308237555358895379733953547076568008928003321626409756969684639790721342537063985710653701648249163776257 (-501606885227767890801/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_7 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 3171967121204878112749865543346086092550546120451193854689588469358078396013313053133016614929672518295099917310089092649088998705105327188803667763831093589842817173519278005765979585746715921974998973984750011504414650122092300941376936948027522 (-2449625339590783167/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_8 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 3199444315632236479714995307472087968684802340979422546201619346110323146910183428512572312859346124624728912597988838685304328373790522950511210967439279225316717664206597633595403543225230820131773350442381722999915984793478076916822442713739392 (-1225039246754438517/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_39_9 : ReplayLeaf 58 7 := (decodeReplayLeaf 16 2540224430801367339611158034538071634531591648076633112026937264596935509119139526347464971536667601498442658031023525097729471685313627224248782045286873144337942015584393585538086934517845866586731068908786717922016521507002285570095583271747846 (-1233008919419870178147/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_39 : ChartTree 58 7 :=
  .split 2 false
    (.split 0 true
      (.split 1 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350B4Span17_39_0)
            (.leaf leaf_adv350B4Span17_39_1))
          (.leaf leaf_adv350B4Span17_39_2))
        (.leaf leaf_adv350B4Span17_39_3))
      (.leaf leaf_adv350B4Span17_39_4))
    (.split 2 true
      (.leaf leaf_adv350B4Span17_39_5)
      (.split 0 false
        (.split 0 true
          (.leaf leaf_adv350B4Span17_39_6)
          (.leaf leaf_adv350B4Span17_39_7))
        (.split 0 true
          (.leaf leaf_adv350B4Span17_39_8)
          (.leaf leaf_adv350B4Span17_39_9))))

private theorem support_adv350B4Span17_39 : ∀ j, ((model_adv350B4Span17_39.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_39_0_valid : leaf_adv350B4Span17_39_0.Valid model_adv350B4Span17_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B4Span17_39_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_1_valid : leaf_adv350B4Span17_39_1.Valid model_adv350B4Span17_39 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B4Span17_39_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_2_valid : leaf_adv350B4Span17_39_2.Valid model_adv350B4Span17_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B4Span17_39_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_3_valid : leaf_adv350B4Span17_39_3.Valid model_adv350B4Span17_39 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_39_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_4_valid : leaf_adv350B4Span17_39_4.Valid model_adv350B4Span17_39 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 true true) leaf_adv350B4Span17_39_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_5_valid : leaf_adv350B4Span17_39_5.Valid model_adv350B4Span17_39 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_adv350B4Span17_39_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_6_valid : leaf_adv350B4Span17_39_6.Valid model_adv350B4Span17_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true false) leaf_adv350B4Span17_39_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_7_valid : leaf_adv350B4Span17_39_7.Valid model_adv350B4Span17_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false false).bisect 0 true true) leaf_adv350B4Span17_39_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_8_valid : leaf_adv350B4Span17_39_8.Valid model_adv350B4Span17_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B4Span17_39_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_39_9_valid : leaf_adv350B4Span17_39_9.Valid model_adv350B4Span17_39 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_39) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_adv350B4Span17_39_9 (by decide +kernel)

private theorem valid_adv350B4Span17_39 : tree_adv350B4Span17_39.Valid model_adv350B4Span17_39 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B4Span17_39_0_valid,leaf_adv350B4Span17_39_1_valid⟩,leaf_adv350B4Span17_39_2_valid⟩,leaf_adv350B4Span17_39_3_valid⟩,leaf_adv350B4Span17_39_4_valid⟩,⟨leaf_adv350B4Span17_39_5_valid,⟨⟨leaf_adv350B4Span17_39_6_valid,leaf_adv350B4Span17_39_7_valid⟩,⟨leaf_adv350B4Span17_39_8_valid,leaf_adv350B4Span17_39_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_39 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_39.orders model_adv350B4Span17_39.signs := by
    simpa only [model_adv350B4Span17_39,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_39.orders model_adv350B4Span17_39.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_39.orders model_adv350B4Span17_39.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_39.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_35_3_valid
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_35_2_valid
    · exact cap_adv350B4Span17_36_6_valid
    · exact cap_adv350B4Span17_35_4_valid
    · exact cap_adv350B4Span17_36_7_valid
    · exact cap_adv350B4Span17_36_9_valid
  have hExtra : model_adv350B4Span17_39.extra.eval (chartPoint p X)≤model_adv350B4Span17_39.extra.bound := by
    simp only [model_adv350B4Span17_39,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_39.signs i (model_adv350B4Span17_39.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_39 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_39,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_39 valid_adv350B4Span17_39
private def model_adv350B4Span17_40 : ChartReplay 64 16 3 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 317741953086095350067473656920692651746828017040139507628328395020291366179482489409684164879235531173823530457664583874673542257261527898187308018380663392614734176316550991695604216665103940655723905426534997487744193583809722293811174010674542145382986189998691439798414277207189514027502248894027776288686294870472986778293043143297016229052618475389728775794467188374790933600522672435495252050801109696941461 j.val
  caps := ![cap_adv350B4Span17_35_1,cap_adv350B4Span17_35_2,cap_adv350B4Span17_35_4]
  extra := asRow 0 0

private def leaf_adv350B4Span17_40_0 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 4417221525426054765036248888620044275251443252274212204596139823479054437740557027453796495621191455315676675171896072579993061325829893354011531008435372930757838821767915444516904237640586560677586891022884272329233121612995852185298689511342214 (-635951349660486483/125000000000000000:ℚ) true)
private def leaf_adv350B4Span17_40_1 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 4263965965455253939475871787171360628005001639534335460884436231424758084255556188065784710309544876488220593041492293883560313723648096819785270352513582134048982887194071903926637342471450840885067164678694320111152862516700057012637294613233796 (-2455548015902169933/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_40_2 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 4159666159995784840224677352926003924001674864363232914768321560088330130005212874862930214997308977183695750184923421540560195518450280362846092893669696030617254631731159391758190862543681587626729512519261712903052641757216025638439748095471750 (-1197741748178228559/250000000000000000:ℚ) true)

private def tree_adv350B4Span17_40 : ChartTree 16 3 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B4Span17_40_0)
      (.leaf leaf_adv350B4Span17_40_1))
    (.leaf leaf_adv350B4Span17_40_2)

private theorem support_adv350B4Span17_40 : ∀ j, ((model_adv350B4Span17_40.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_40_0_valid : leaf_adv350B4Span17_40_0.Valid model_adv350B4Span17_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B4Span17_40_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_40_1_valid : leaf_adv350B4Span17_40_1.Valid model_adv350B4Span17_40 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_40) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_40_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_40_2_valid : leaf_adv350B4Span17_40_2.Valid model_adv350B4Span17_40 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_40) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B4Span17_40_2 (by decide +kernel)

private theorem valid_adv350B4Span17_40 : tree_adv350B4Span17_40.Valid model_adv350B4Span17_40 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B4Span17_40_0_valid,leaf_adv350B4Span17_40_1_valid⟩,leaf_adv350B4Span17_40_2_valid⟩

theorem middlePrimal_replay_adv350B4Span17_40 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_40.orders model_adv350B4Span17_40.signs := by
    simpa only [model_adv350B4Span17_40,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_40.orders model_adv350B4Span17_40.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_40.orders model_adv350B4Span17_40.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_40.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_35_2_valid
    · exact cap_adv350B4Span17_35_4_valid
  have hExtra : model_adv350B4Span17_40.extra.eval (chartPoint p X)≤model_adv350B4Span17_40.extra.bound := by
    simp only [model_adv350B4Span17_40,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_40.signs i (model_adv350B4Span17_40.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_40 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_40,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_40 valid_adv350B4Span17_40
private def model_adv350B4Span17_41 : ChartReplay 64 27 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 575170761237009037973934663245355235538268717270867691088512094756148557750692075804003825653235376342192765902351782042965961156460126767560740848003540176466558933125015626512646697608538522808809812425735747691196641791942802994550826647858477307380447736153000476076393313610621615197664644271438232784966038941452994306883079436229786624379374515732589137224512649740340410258547068443706616025470995371893858014793853288677577033339145164439999201528179078718890785319103085996060130959961881131869163594323706181543796109868258851430699942434407932695827733694512316899368687951486563725784641605751081351398568560360168316755747418412727815490422824038400291132550742189533531357404226562007 j.val
  caps := ![cap_adv350B4Span17_36_7,cap_adv350B4Span17_35_1,cap_adv350B4Span17_36_10,cap_adv350B4Span17_35_0,cap_adv350B4Span17_35_2,cap_adv350B4Span17_35_4,cap_adv350B4Span17_36_6]
  extra := asRow 0 0

private def leaf_adv350B4Span17_41_0 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4425282112998151338390793404266089679040813813825401109520503636337826414289523821011909696786488130811658043969336522970866988372635224841242327348021895042681729749167644347506011514267443969919413592850831580683514893607308333818605199893364992 (-1274223665930710893/250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_41_1 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4109505656767407467826115880388364728473273837545514164269669467691226751957299520074583515389813759946268414240285924859435467208634822366836747666671868743326981395761966985181692159335164528077552191191529878728925936345122914593217673128034432 (-2366596895016703053/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_41_2 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4259099721453546788079029684769490854416838404638030788252165647558901726801824376011496475774480924525560600746634513638723322532192332748564226777178949824831122186582747147518729202474255750644562211482668486527268158401782990252813234571608323 (-153296601675568979031/31250000000000000000:ℚ) true)
private def leaf_adv350B4Span17_41_3 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4089646564641888226948020119701847062318909952735175828414973460144545822152879567836228467512094265243108217705937858964215563227873591777122964141332250186603678595205707814986887255995688195863609802954461646839224865861089717620017307382915331 (-2943950419587513/625000000000000:ℚ) true)
private def leaf_adv350B4Span17_41_4 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4227056317627028089396721547949413268776965238487499634114237993909148086215062195685614194705710568902280862787875688644336105155369982990510036236746794527634988595592460163655686604073273269539868145680921022242074959757781832291539470833700994 (-48685847409439581/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_41_5 : ReplayLeaf 27 7 := (decodeReplayLeaf 16 4360424706880283758282693270135852165755508116239534406199683576125685983173160763054902451681783615617319665103928869152833980962969888029153712938812805521176669967946699605070350871443232764328448363644327503863916159818895937949034537596526726 (-2511097041764725317/500000000000000000:ℚ) true)

private def tree_adv350B4Span17_41 : ChartTree 27 7 :=
  .split 2 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv350B4Span17_41_0)
            (.leaf leaf_adv350B4Span17_41_1))
          (.leaf leaf_adv350B4Span17_41_2))
        (.leaf leaf_adv350B4Span17_41_3))
      (.leaf leaf_adv350B4Span17_41_4))
    (.leaf leaf_adv350B4Span17_41_5)

private theorem support_adv350B4Span17_41 : ∀ j, ((model_adv350B4Span17_41.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_41_0_valid : leaf_adv350B4Span17_41_0.Valid model_adv350B4Span17_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350B4Span17_41_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_41_1_valid : leaf_adv350B4Span17_41_1.Valid model_adv350B4Span17_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B4Span17_41_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_41_2_valid : leaf_adv350B4Span17_41_2.Valid model_adv350B4Span17_41 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_41) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B4Span17_41_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_41_3_valid : leaf_adv350B4Span17_41_3.Valid model_adv350B4Span17_41 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_41) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_41_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_41_4_valid : leaf_adv350B4Span17_41_4.Valid model_adv350B4Span17_41 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_41) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv350B4Span17_41_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_41_5_valid : leaf_adv350B4Span17_41_5.Valid model_adv350B4Span17_41 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_41) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B4Span17_41_5 (by decide +kernel)

private theorem valid_adv350B4Span17_41 : tree_adv350B4Span17_41.Valid model_adv350B4Span17_41 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B4Span17_41_0_valid,leaf_adv350B4Span17_41_1_valid⟩,leaf_adv350B4Span17_41_2_valid⟩,leaf_adv350B4Span17_41_3_valid⟩,leaf_adv350B4Span17_41_4_valid⟩,leaf_adv350B4Span17_41_5_valid⟩

theorem middlePrimal_replay_adv350B4Span17_41 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_41.orders model_adv350B4Span17_41.signs := by
    simpa only [model_adv350B4Span17_41,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_41.orders model_adv350B4Span17_41.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_41.orders model_adv350B4Span17_41.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_41.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_36_7_valid
    · exact cap_adv350B4Span17_35_1_valid
    · exact cap_adv350B4Span17_36_10_valid
    · exact cap_adv350B4Span17_35_0_valid
    · exact cap_adv350B4Span17_35_2_valid
    · exact cap_adv350B4Span17_35_4_valid
    · exact cap_adv350B4Span17_36_6_valid
  have hExtra : model_adv350B4Span17_41.extra.eval (chartPoint p X)≤model_adv350B4Span17_41.extra.bound := by
    simp only [model_adv350B4Span17_41,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_41.signs i (model_adv350B4Span17_41.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_41 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_41,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_41 valid_adv350B4Span17_41
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_35 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_36 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_37 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_38 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_39 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_40 p ha hb X h
  · exact middlePrimal_replay_adv350B4Span17_41 p ha hb X h

#print axioms solution
