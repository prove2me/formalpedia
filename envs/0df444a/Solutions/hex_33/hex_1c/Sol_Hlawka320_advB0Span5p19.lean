-- Prove2me | solution 1 for Hlawka320.advB0Span5p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:42:58.959829+00:00
-- url     : https://prove2.me/submissions/423a8c56-68e5-4c0b-a9da-fdeb09dad192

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
private def cap_adv320B0Span5p19_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p19_0_0_valid : cap_adv320B0Span5p19_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p19_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p19_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p19_0_1_valid : cap_adv320B0Span5p19_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p19_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p19_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p19_0_2_valid : cap_adv320B0Span5p19_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p19_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p19_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p19_0_3_valid : cap_adv320B0Span5p19_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p19_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p19_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p19_0_4_valid : cap_adv320B0Span5p19_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p19_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p19_0 : ChartReplay 64 20 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 24298775150792949282785990216104947394534785593900926079749877409703194148605198130639089400211335324404579987489169725951442209410810016747178295793137671058766829260096629968839284594444530441471131131323589536147205050351620640290080981398321278452579698692336602473840735808222873377484749401398122841723510390392205731671870478541985559241413839342069508059009596483398568689116214782249851531162246241127361277678716775324063620558045816867680672840722825379348065739824082143781781980552655990552305100849117188 j.val
  caps := ![cap_adv320B0Span5p19_0_0,cap_adv320B0Span5p19_0_1,cap_adv320B0Span5p19_0_2,cap_adv320B0Span5p19_0_3,cap_adv320B0Span5p19_0_4]
  extra := asRow 0 0

private def leaf_adv320B0Span5p19_0_0 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 2987457535709915751351160256435802891160494474237951521121154593595483820227530290905836574808065365612703079759695806565079149929295921969920708578688380182912900423288654752487633509372525832179403045493433982544525189126427434542640141858464000 (-494275060175996581923/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p19_0_1 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 3061228644543316478169722628055514036654837335144118684263088780746891625983074311309971483648410785436444831026805962071271258071723209321474731816055466380112904095968732562286858322895312091002685219393734995910496943339105571669842871082356866 (-469899926555443377/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p19_0_2 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 2418868730018258287647962713815285324078299440053020053844181754732127496530696418786965683042436967580060629088657418364924740099478404006624070893819553033166962485110912376967303564758437270487217617504491387953851300758282714884198307543953666 (-967158975875113496127/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p19_0_3 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 2864087261066272620594054686218506043056147867572321213017132744967820334332444521664422731558452097665369998528211076306256126206163187904265483724544819467566642694472547065389746702526581267252940561238936427633629874515116349025972162959708288 (-248102542402575627/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p19_0_4 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 1788127674360903979740865110908327372111931409891284112142411179255936879989519991478523869296916271776209909894723630917597637425735098062967558131558794673042200954188670547990500679556092718104331358060741378293358852789613423335035963325866240 (-394297200961920792939/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p19_0_5 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 1855446515494034095521098650239124324813399431690506477270011002721688429889221397781615467248285652938071015839877517059520997254333826229184576055583766299129886870759404769567235438221784366694020938850870257227415153921911639482259549477978242 (-38652251690786907/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p19_0_6 : ReplayLeaf 20 5 := (decodeReplayLeaf 16 2209792564442819892745599785081531785322266052455078045962630251170939018676105788621367479040210977269680683426244997085810482315194240364524835625625253953734236739141496737144303876353750144414656964810575691008383286671466393065999075596071040 (-990976904029644669279/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p19_0 : ChartTree 20 5 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B0Span5p19_0_0)
          (.leaf leaf_adv320B0Span5p19_0_1))
        (.leaf leaf_adv320B0Span5p19_0_2))
      (.leaf leaf_adv320B0Span5p19_0_3))
    (.split 0 false
      (.split 0 true
        (.leaf leaf_adv320B0Span5p19_0_4)
        (.leaf leaf_adv320B0Span5p19_0_5))
      (.leaf leaf_adv320B0Span5p19_0_6))

private theorem support_adv320B0Span5p19_0 : ∀ j, ((model_adv320B0Span5p19_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p19_0_0_valid : leaf_adv320B0Span5p19_0_0.Valid model_adv320B0Span5p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B0Span5p19_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p19_0_1_valid : leaf_adv320B0Span5p19_0_1.Valid model_adv320B0Span5p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span5p19_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p19_0_2_valid : leaf_adv320B0Span5p19_0_2.Valid model_adv320B0Span5p19_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span5p19_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p19_0_3_valid : leaf_adv320B0Span5p19_0_3.Valid model_adv320B0Span5p19_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p19_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p19_0_4_valid : leaf_adv320B0Span5p19_0_4.Valid model_adv320B0Span5p19_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 0 true false) leaf_adv320B0Span5p19_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p19_0_5_valid : leaf_adv320B0Span5p19_0_5.Valid model_adv320B0Span5p19_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p19_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p19_0_6_valid : leaf_adv320B0Span5p19_0_6.Valid model_adv320B0Span5p19_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p19_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p19_0_6 (by decide +kernel)

private theorem valid_adv320B0Span5p19_0 : tree_adv320B0Span5p19_0.Valid model_adv320B0Span5p19_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p19_0_0_valid,leaf_adv320B0Span5p19_0_1_valid⟩,leaf_adv320B0Span5p19_0_2_valid⟩,leaf_adv320B0Span5p19_0_3_valid⟩,⟨⟨leaf_adv320B0Span5p19_0_4_valid,leaf_adv320B0Span5p19_0_5_valid⟩,leaf_adv320B0Span5p19_0_6_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p19_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p19_0.orders model_adv320B0Span5p19_0.signs := by
    simpa only [model_adv320B0Span5p19_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p19_0.orders model_adv320B0Span5p19_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p19_0.orders model_adv320B0Span5p19_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p19_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p19_0_0_valid
    · exact cap_adv320B0Span5p19_0_1_valid
    · exact cap_adv320B0Span5p19_0_2_valid
    · exact cap_adv320B0Span5p19_0_3_valid
    · exact cap_adv320B0Span5p19_0_4_valid
  have hExtra : model_adv320B0Span5p19_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p19_0.extra.bound := by
    simp only [model_adv320B0Span5p19_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p19_0.signs i (model_adv320B0Span5p19_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p19_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p19_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p19_0 valid_adv320B0Span5p19_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p19_0 p ha hb X h

#print axioms solution
