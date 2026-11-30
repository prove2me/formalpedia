-- Prove2me | solution 1 for Hlawka350.advB2Span11p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:36:09.722471+00:00
-- url     : https://prove2.me/submissions/198e5861-00c1-4279-9075-c3774eb82a4f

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
private def cap_adv350B2Span11_41_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_41_0_valid : cap_adv350B2Span11_41_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_41_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_41_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_41_1_valid : cap_adv350B2Span11_41_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_41_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_41_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_41_2_valid : cap_adv350B2Span11_41_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_41_2) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_41_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_41_3_valid : cap_adv350B2Span11_41_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_41_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_41_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_41_4_valid : cap_adv350B2Span11_41_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_41_4) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_41_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_41_5_valid : cap_adv350B2Span11_41_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_41_5) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_41 : ChartReplay 64 29 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 1099876879455821303055398301488336236386895979201492654014323137834262393473197973360937768038082877136230152386269298238949688317474990026536821674833905833338011849837190269649116399972689945632786666777284469635927466631457879238984332802308466189327822288027126257651986871219408617641138887063209595135222749394377367857640363484829464508515687661474762775823489450767769663761015660251010009580732660139906901546034065207292650821719299075221376636250986148158062893287991945704700714942847239118577569940622859114011433121082375262062256155161049587449747572877593405593470623656260419304640001075461922894182279716409938631021974049268495977882667285186136194197175911084094659916243242400176672615273977068803524257543401128138296500600199824 j.val
  caps := ![cap_adv350B2Span11_41_0,cap_adv350B2Span11_41_1,cap_adv350B2Span11_41_2,cap_adv350B2Span11_41_3,cap_adv350B2Span11_41_4,cap_adv350B2Span11_41_5]
  extra := asRow 0 0

private def leaf_adv350B2Span11_41_0 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4223466790013766223035850799146228591637937969768815034146811983933044364546329800545007410501621339174288061887400713818199839156578691313428733300984194660678226858749443421329455695034102428174880524705390162391885027843788350976048197380473088 (-1216112605718903661/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_41_1 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3813174224594058206704337995835921232259212641443705484744763164436116949202752177289473831034547929308104213519602538541669746859883943034330304200847374866273555593757674962837359155124169831211128904661320939287553414542619554241485203899400322 (-548986110770836467/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_41_2 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3922566439560394514144625342898338679764215127936903553316983353755991689614206290604381686240062890955829751089637545522319124767671624029078945104959026124352095704796347505622890472290232224223546299403653541372500031371242639273769173657813120 (-225894164674511337/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_41_3 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4063790348895004544457928378933427072642132770974298529001059238901647757003059312966630663873260069935076829013998103560683834834994309696869134548562825873054104165847038144015923506196150864431661310235888538003171439211872808998183444538220803 (-1170135079102567054071/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_41_4 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 3962639617439188526349955326901736583541896210029132556739565569152052196411628555679958871785236136454361434656104911951989761000518747722649531095913890737481295123877247219309048930950480788441129963927859493804943250965807685202174744213168262 (-1141009568704905411/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_41_5 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4041616934822649381182946543172623025833568212372912120341083258954844136415842997869610211466389800380928725820473844958184713506634502856543263104565066744779017029239294876254285846885522697992482556422906879077253518686750322129571978474967299 (-1163750419808551053963/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_41_6 : ReplayLeaf 29 6 := (decodeReplayLeaf 16 4163377899811075401039457894133194529137934722460211216441277399488585125566589647243507344358982074454481388384856965929920382895096058701206456778799828549637234627617991666107549187453247675442862584847878935013457913446387718790436375535911040 (-299702627049522291/62500000000000000:ℚ) true)

private def tree_adv350B2Span11_41 : ChartTree 29 6 :=
  .split 2 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv350B2Span11_41_0)
              (.leaf leaf_adv350B2Span11_41_1))
            (.leaf leaf_adv350B2Span11_41_2))
          (.leaf leaf_adv350B2Span11_41_3))
        (.leaf leaf_adv350B2Span11_41_4))
      (.leaf leaf_adv350B2Span11_41_5))
    (.leaf leaf_adv350B2Span11_41_6)

private theorem support_adv350B2Span11_41 : ∀ j, ((model_adv350B2Span11_41.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_41_0_valid : leaf_adv350B2Span11_41_0.Valid model_adv350B2Span11_41 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv350B2Span11_41_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_41_1_valid : leaf_adv350B2Span11_41_1.Valid model_adv350B2Span11_41 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv350B2Span11_41_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_41_2_valid : leaf_adv350B2Span11_41_2.Valid model_adv350B2Span11_41 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_41_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_41_3_valid : leaf_adv350B2Span11_41_3.Valid model_adv350B2Span11_41 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_41_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_41_4_valid : leaf_adv350B2Span11_41_4.Valid model_adv350B2Span11_41 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_41_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_41_5_valid : leaf_adv350B2Span11_41_5.Valid model_adv350B2Span11_41 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv350B2Span11_41_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_41_6_valid : leaf_adv350B2Span11_41_6.Valid model_adv350B2Span11_41 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_41) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B2Span11_41_6 (by decide +kernel)

private theorem valid_adv350B2Span11_41 : tree_adv350B2Span11_41.Valid model_adv350B2Span11_41 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_41_0_valid,leaf_adv350B2Span11_41_1_valid⟩,leaf_adv350B2Span11_41_2_valid⟩,leaf_adv350B2Span11_41_3_valid⟩,leaf_adv350B2Span11_41_4_valid⟩,leaf_adv350B2Span11_41_5_valid⟩,leaf_adv350B2Span11_41_6_valid⟩

theorem middlePrimal_replay_adv350B2Span11_41 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_41.orders model_adv350B2Span11_41.signs := by
    simpa only [model_adv350B2Span11_41,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_41.orders model_adv350B2Span11_41.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_41.orders model_adv350B2Span11_41.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_41.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_41_0_valid
    · exact cap_adv350B2Span11_41_1_valid
    · exact cap_adv350B2Span11_41_2_valid
    · exact cap_adv350B2Span11_41_3_valid
    · exact cap_adv350B2Span11_41_4_valid
    · exact cap_adv350B2Span11_41_5_valid
  have hExtra : model_adv350B2Span11_41.extra.eval (chartPoint p X)≤model_adv350B2Span11_41.extra.bound := by
    simp only [model_adv350B2Span11_41,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_41.signs i (model_adv350B2Span11_41.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_41 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_41,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_41 valid_adv350B2Span11_41
private def cap_adv350B2Span11_42_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_42_0_valid : cap_adv350B2Span11_42_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_42_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_42_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_42_6_valid : cap_adv350B2Span11_42_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_42_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_42 : ChartReplay 64 26 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 7329236649756880430353065171036104691918754058680204345327113560910472320797859445131463785139925195452097743149050099999408067433172116989270359026672019210636465343814251441778463749681661061758826309060722156300489300454127158603511617708423816306833245757554276277583430879491023284302490273500886275015350668189440293278784297382363350504861948951889269089961694815771430892505132074558572503020082117686229527780089432000638346926301334885422312696578351080918937048094797854340156461887852138536410765617123848719344795885163563966640606782797729089085175906554210183323160729615040562393472041613829169122863311073715948431326943486240568923119717984450430352263047 j.val
  caps := ![cap_adv350B2Span11_42_0,cap_adv350B2Span11_41_0,cap_adv350B2Span11_41_2,cap_adv350B2Span11_41_4,cap_adv350B2Span11_41_3,cap_adv350B2Span11_41_5,cap_adv350B2Span11_42_6]
  extra := asRow 0 0

private def leaf_adv350B2Span11_42_0 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 4215924848939276670602907592482939736170680237868518838706039046797989481891161922640696367362368455843224375731384953395672818067953211158012894872665271327729276687766581518682431729627076199208494095258222778557821332182315217562010062677737728 (-606970487594278059/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_42_1 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3847851311793044147811760127913597197642813609295899283192168909149404775535550617874982830540785661104422461585759902090866595404246970303985909756498572246839703595744653203607551631783500601023771789505198646559172102417636034931765521070248064 (-55397860452052709091/12500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_42_2 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 4033400404272389558805939619329470289183724664460111416587459726410259589510726633695960677845954512016499186885948726129992243125340836708159667215582710509968925702329253778256955578937368127026619542990658203490288122263825240969743409190305924 (-1161384545738714481/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_42_3 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 4088342238506182300102508567828423231295423381870726336304409617415847089662867498457560614785153451460063293507381526409577616329056268573477857451297517746140987503098508727678308524531230689963778557127311439996061305666323304777405181464236292 (-470881839562897431429/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_42_4 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3905249970735244832205272073463578584399648859128452315901839641635279500657587053400351697642933471889970031133289438226654553151036854226784300533402271421722401362694947366851340885849961075120534712753275973807139083366629211340471938325467270 (-281121167516492859/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_42_5 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 3940622068204201474669660579814244186557330397766535417115624642227345279250873896273134216462646969034698255328038351223348551056956773535330057176580015636386007623610991796830219676198395626634173312274940766394779798999041569531415831190675586 (-1134669812030437779/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_42 : ChartTree 26 7 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv350B2Span11_42_0)
            (.leaf leaf_adv350B2Span11_42_1))
          (.leaf leaf_adv350B2Span11_42_2))
        (.leaf leaf_adv350B2Span11_42_3))
      (.leaf leaf_adv350B2Span11_42_4))
    (.leaf leaf_adv350B2Span11_42_5)

private theorem support_adv350B2Span11_42 : ∀ j, ((model_adv350B2Span11_42.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_42_0_valid : leaf_adv350B2Span11_42_0.Valid model_adv350B2Span11_42 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_42) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv350B2Span11_42_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_42_1_valid : leaf_adv350B2Span11_42_1.Valid model_adv350B2Span11_42 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_42) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B2Span11_42_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_42_2_valid : leaf_adv350B2Span11_42_2.Valid model_adv350B2Span11_42 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_42) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_42_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_42_3_valid : leaf_adv350B2Span11_42_3.Valid model_adv350B2Span11_42 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_42) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_42_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_42_4_valid : leaf_adv350B2Span11_42_4.Valid model_adv350B2Span11_42 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_42) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_42_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_42_5_valid : leaf_adv350B2Span11_42_5.Valid model_adv350B2Span11_42 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_42) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B2Span11_42_5 (by decide +kernel)

private theorem valid_adv350B2Span11_42 : tree_adv350B2Span11_42.Valid model_adv350B2Span11_42 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv350B2Span11_42_0_valid,leaf_adv350B2Span11_42_1_valid⟩,leaf_adv350B2Span11_42_2_valid⟩,leaf_adv350B2Span11_42_3_valid⟩,leaf_adv350B2Span11_42_4_valid⟩,leaf_adv350B2Span11_42_5_valid⟩

theorem middlePrimal_replay_adv350B2Span11_42 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_42.orders model_adv350B2Span11_42.signs := by
    simpa only [model_adv350B2Span11_42,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_42.orders model_adv350B2Span11_42.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_42.orders model_adv350B2Span11_42.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_42.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_42_0_valid
    · exact cap_adv350B2Span11_41_0_valid
    · exact cap_adv350B2Span11_41_2_valid
    · exact cap_adv350B2Span11_41_4_valid
    · exact cap_adv350B2Span11_41_3_valid
    · exact cap_adv350B2Span11_41_5_valid
    · exact cap_adv350B2Span11_42_6_valid
  have hExtra : model_adv350B2Span11_42.extra.eval (chartPoint p X)≤model_adv350B2Span11_42.extra.bound := by
    simp only [model_adv350B2Span11_42,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_42.signs i (model_adv350B2Span11_42.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_42 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_42,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_42 valid_adv350B2Span11_42
private def model_adv350B2Span11_43 : ChartReplay 64 23 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 6879654108029742198699975606099851651534060187054265183322250100717011690362097303685715622269933292927919881537798148908064106057215853326271066557942995589952096321917631093164608889826922705698531114854738230409392954538041601005406530316445252991089096308847880308441209093097129794405098878942462009227260082095755353766296184786536325243555763354971926770185102048831911382835513880255732308479163898487658764960608563652425931991711913033094197698325073348415776964571958824139155031073268347002500173762976944723317929699003085518699009203591767509225984100212373869009111871827493429111 j.val
  caps := ![cap_adv350B2Span11_41_3,cap_adv350B2Span11_41_0,cap_adv350B2Span11_42_0,cap_adv350B2Span11_41_4,cap_adv350B2Span11_42_6,cap_adv350B2Span11_41_2,cap_adv350B2Span11_41_5]
  extra := asRow 0 0

private def leaf_adv350B2Span11_43_0 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4223808994598215489134456930510299505994872835251261921233873815932110704306505724067745418554836506252726212736006935552904083528496541830662250861094884094447733647531691661200397834730114241834563608624270678108642930456589366046383680086622464 (-608105574466821862767/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_43_1 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4085972566830165953645812027430251412500524842305912163840674060500426869577354256068912142076433567879861195351402407273821567173081018828699469637296146556050907424270232982779803721679308568553446064201259601354644851089987934927055917698502786 (-9191580185319939/1953125000000000:ℚ) true)
private def leaf_adv350B2Span11_43_2 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4084432672247072190554342631273202760968019362568666629022159249535188783148231174011020640990503830232702462889863129432346322602738738120103583787347474902850384438300176321869732403035000620066621212877279798037532893692569582645386249507246208 (-1176078881277020553/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_43_3 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 4089574362548107793588294112030242664305189951035627837466439628714165533066839195279926300486334730390593210745217110600284269297257368477172408113223917025005045833260308929206918037378274004705097243196851726518729853767605625047910940667117698 (-588779685767577573/125000000000000000:ℚ) true)

private def tree_adv350B2Span11_43 : ChartTree 23 7 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.leaf leaf_adv350B2Span11_43_0)
        (.leaf leaf_adv350B2Span11_43_1))
      (.leaf leaf_adv350B2Span11_43_2))
    (.leaf leaf_adv350B2Span11_43_3)

private theorem support_adv350B2Span11_43 : ∀ j, ((model_adv350B2Span11_43.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_43_0_valid : leaf_adv350B2Span11_43_0.Valid model_adv350B2Span11_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_43_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_43_1_valid : leaf_adv350B2Span11_43_1.Valid model_adv350B2Span11_43 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_43) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_43_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_43_2_valid : leaf_adv350B2Span11_43_2.Valid model_adv350B2Span11_43 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_43) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv350B2Span11_43_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_43_3_valid : leaf_adv350B2Span11_43_3.Valid model_adv350B2Span11_43 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_43) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_43_3 (by decide +kernel)

private theorem valid_adv350B2Span11_43 : tree_adv350B2Span11_43.Valid model_adv350B2Span11_43 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B2Span11_43_0_valid,leaf_adv350B2Span11_43_1_valid⟩,leaf_adv350B2Span11_43_2_valid⟩,leaf_adv350B2Span11_43_3_valid⟩

theorem middlePrimal_replay_adv350B2Span11_43 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_43.orders model_adv350B2Span11_43.signs := by
    simpa only [model_adv350B2Span11_43,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_43.orders model_adv350B2Span11_43.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_43.orders model_adv350B2Span11_43.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_43.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_41_3_valid
    · exact cap_adv350B2Span11_41_0_valid
    · exact cap_adv350B2Span11_42_0_valid
    · exact cap_adv350B2Span11_41_4_valid
    · exact cap_adv350B2Span11_42_6_valid
    · exact cap_adv350B2Span11_41_2_valid
    · exact cap_adv350B2Span11_41_5_valid
  have hExtra : model_adv350B2Span11_43.extra.eval (chartPoint p X)≤model_adv350B2Span11_43.extra.bound := by
    simp only [model_adv350B2Span11_43,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_43.signs i (model_adv350B2Span11_43.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_43 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_43,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_43 valid_adv350B2Span11_43
private def model_adv350B2Span11_44 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 32189743638325736140320028343299218001147449684542470491928877004526800798144418836299188800642526870934591073973261423272065732247794005057972154827167566733770806284891854306369612495966295203059461931504305054365108411292089280304428234522511403794396362018795383975082899004947697526106374004202152757183822566823714563314380453864256548438247513876589635758173129429746698445931878525890859806065083822726088457076469450966783137316988 j.val
  caps := ![cap_adv350B2Span11_41_0,cap_adv350B2Span11_41_3,cap_adv350B2Span11_41_4,cap_adv350B2Span11_41_5]
  extra := asRow 0 0

private def leaf_adv350B2Span11_44_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4220286980631086607786398290278878898097735334052321871080754451067650374501020900539945869459315052094624726528588320962580828015642764088280926467409262761446439417083134571132519200389195000178934463748915544879248796136851541154761408432177664 (-1215197016568883967/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_44_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4050687205642699559045394226817576733437668158708394318651931990510223656573635479100456658752620580137484496085682504954219926665740017492727985897163294614339389895230584946819881425554967953406418516148525376905636796237251188542614941958213762 (-1166362134485933259/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_44_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4013964652922565069672952138557113460262940753324728274945927112315308079203367305186266672507626319394328385878199682032465246104576905214974971258648498218481992737663870577341324416769639688149178688163381060520832329326584922145934757089976448 (-577894090759128177/125000000000000000:ℚ) true)

private def tree_adv350B2Span11_44 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_44_0)
      (.leaf leaf_adv350B2Span11_44_1))
    (.leaf leaf_adv350B2Span11_44_2)

private theorem support_adv350B2Span11_44 : ∀ j, ((model_adv350B2Span11_44.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_44_0_valid : leaf_adv350B2Span11_44_0.Valid model_adv350B2Span11_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_44_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_44_1_valid : leaf_adv350B2Span11_44_1.Valid model_adv350B2Span11_44 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_44) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_44_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_44_2_valid : leaf_adv350B2Span11_44_2.Valid model_adv350B2Span11_44 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_44) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_44_2 (by decide +kernel)

private theorem valid_adv350B2Span11_44 : tree_adv350B2Span11_44.Valid model_adv350B2Span11_44 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_44_0_valid,leaf_adv350B2Span11_44_1_valid⟩,leaf_adv350B2Span11_44_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_44 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_44.orders model_adv350B2Span11_44.signs := by
    simpa only [model_adv350B2Span11_44,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_44.orders model_adv350B2Span11_44.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_44.orders model_adv350B2Span11_44.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_44.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_41_0_valid
    · exact cap_adv350B2Span11_41_3_valid
    · exact cap_adv350B2Span11_41_4_valid
    · exact cap_adv350B2Span11_41_5_valid
  have hExtra : model_adv350B2Span11_44.extra.eval (chartPoint p X)≤model_adv350B2Span11_44.extra.bound := by
    simp only [model_adv350B2Span11_44,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_44.signs i (model_adv350B2Span11_44.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_44 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_44,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_44 valid_adv350B2Span11_44
private def cap_adv350B2Span11_45_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_45_1_valid : cap_adv350B2Span11_45_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_45_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_45_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_45_2_valid : cap_adv350B2Span11_45_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_45_2) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_45_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_45_3_valid : cap_adv350B2Span11_45_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_45_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_45_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_45_6_valid : cap_adv350B2Span11_45_6.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_45_6) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_45_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6779395183953/10000000000000:ℚ),(913451/2500000:ℚ),(913451/2500000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_45_9_valid : cap_adv350B2Span11_45_9.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_45_9) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_45 : ChartReplay 64 94 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 482461416265044912194501692006363871458562426504588467711895709224475922734564456277719447029995475374703084109267511807618245729978156479925896105367490685576615813130057741515283558004511559925314169297194263186653365005830526722414180016621906111619613929530665818344861092875071385724117111971475182728917840027807381202068662251284412764237367360543707769373315835754695582001858297319359982925742391321274242571022279402479918472962549379685863236190381557135114442912652250769846040401296028066707925731435263978563939420725405646398610120179762440013812030321199617272429595320383353853591000371272885983527148025211018084012035803881961359318661141830657709518758013326352609348384521650218332653039902887904540872715319424085154900208945974847320675619337714404542580150776376766872999345522832177065849335820208277157579352516777975705175521496680034554045174724571560710521712673943821507871793353985716701428651431355545649111228202656842984856348691975316140517318593245144433789798773803391602271427476737590131545711143139702965473259523288332307686645187036794275976021132661828225759537575258473570264659185173378004040757355716022665407473718031933039057600515508851259043450195300986891877474782989341999558006342779916044022457397796079235699012836413628849335972863228762369196288013705846554916264409008383370271178600076375152233963913048657681025137289857032394595941353244170110198678158743787543488144162705120776073436532171255081292740495104222439268060369719312682248292283344981363871205028252315544807382195399210889351322789643132629097827718805528329679423693553331280740643985299724797269514906912208662358685642401262881971579722792642570131740283948821634523797875348283257478203499865085942288257041455022537084338414418150844098367100567122751666081190184446478769020122955498913438295030543808051482477881019219809471664183039335601382122378472922169467318491292169363168743056910133798302144143982331626599474805405175229203159875922696791943694163649081378508084372890690670826760759216755709477420596701645467179578485174265911317936583491320511548098735038718571563958833348968972562719036457362011482507417017929706294379147838983273858894011548700877534793008369154028487297027465578613358366341158655839031446535772782615381974969163756006199768739481477578925258263496756111010150837576842975734807257517010613164603849152200223402553379873366052311143006820756472520380660749543180166 j.val
  caps := ![cap_adv350B2Span11_41_0,cap_adv350B2Span11_45_1,cap_adv350B2Span11_45_2,cap_adv350B2Span11_45_3,cap_adv350B2Span11_41_4,cap_adv350B2Span11_41_5,cap_adv350B2Span11_45_6,cap_adv350B2Span11_41_1,cap_adv350B2Span11_42_0,cap_adv350B2Span11_45_9,cap_adv350B2Span11_41_2]
  extra := asRow 0 0

private def leaf_adv350B2Span11_45_0 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4220584462634359465955242407661757696296399936631656075942226827744980278931201140559615542838428729094257210416580651771778704093722394816771767475915201463396998977824029429351381946734751280221737881673694256394513466088255430029469985847595138 (-607641340831226272749/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_1 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4181668784339091867053152228220951291697658032678631525053361330111328633575260015965354901641327572989755895887943682661299986475579349548455030021689561147064375613097889406064294932942238241534141300994510629505797324028126073822595385515905154 (-1204077205940968119/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_2 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4205708669420163703241046039702957973915463962347205976529141411743257832865486668874513932802061023592880865796953069146772473859635717249049825174753122761167358465994830126549196694247976849588192232997626165897545255892662657338467807050657922 (-24219985835311497/5000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_3 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3793589927594582761916690847561289943503872665302479723927180470815809722599122245026772844453993748316467570090952006183661294270878865004831338369932199680488171826317169157644581890439301526147684985406893793113000020023582965102160657159827584 (-1092333094542863709/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_4 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3472242475539824427591156022172848087418671128969298569425129234593060871191122689047763677054573871632978402721803115781137437392894358720600526874480864671545080344691947927923047952230327880895927194080531269585448751871621797237503429314330754 (-39992149112994357/10000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_5 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4190217569546014992128307513183317592267877915941575715945660734282338969940335546812252714103644521634021749317601093311951082132701964141466885540127787916832067688217933408089900037639835345252905105947914318350622814612300836505549015170560134 (-603269384986973377509/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_6 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4195582169485786412247072686897084641682577171005003520450956089689829273245035847284025023219077888041827073953989922919854203074387708847757007996491166587733881502209666503330588935653666492617150877148827959451291472174479551213309648975241346 (-604041733950707838489/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_7 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4035332591688973514473401377709594296214099634946986027307351435895513331030920548221112951271227578796196700552496687722250343673209523906731288300481532504857321774227163616494068371581320865485353961808590962854012290324338262251009420266127490 (-290485223691474843387/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_8 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4154762069802784278805829967071577082449204430337327547479104224322526427879627366775023611358381291727342767900643505250474598187100256951768098857926865532224939598372313807813840528996442719749067305916409289179467385466660456432006737816436869 (-239265929917564102677/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_9 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4166733317605107590798593005965173423753168593573375872164777928417888568329856426361285290361516625004433480192776187871767812894986658992758014438173314214414128165609400264452048323080827428929646735232426405961722595468184957137104376205418628 (-239955336236702310819/50000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_10 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3985672423965443749943200686909792299569468811922494547064993768534526527093852261758166544606731530928464253394905801685796101577126622407795468182404528850046278446944911255224948944634721200888905586593585013652431492284559188776597361069277314 (-117124327840534473/25000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_11 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3599090536461116142126203736389161847603553513849808643663649884965326806483560761647260083132157660167272137969170839852983121588639969355948076152701718452951130098323270150029605484763006417113831162816350452596663972391260568540439127936336393 (-292050869775026691/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_12 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 4219305480162883698255012238155962968740636381345618541324007434189399907901056136955868205156064463552511496871718588732038143353647016852180027755672362530445645562713894450492271864186589252512032013844023039304421016893966878043241501039657480 (-1214914407891568876449/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_13 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3966710153734216741299485606653734614871018156664942508648379158755324550475835015189450692142765663255147018843865352811433430788300185981801927216786078358661115726377257730605647656469982819910217180255573966934874858886530043680512573464559746 (-294515429419612135563/62500000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_14 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3559467215134158578850671838422622076185234661045637056316183268057083637242748192303758698490460400911579048027748680961489193675316947791878149608293146043842262951700488098434069635393063108223690728405588700773261193813059522621538264007397506 (-1172515605001142577/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_15 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 3756013608557725416017908023933186404491167098214793571188397818903489874917504968502868375273239542449192717762293408490125223924705262604587865296268123454613965104245951582024555015946420141175594587280223447925452574519826381038576066852192391 (-243006530846223639/50000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_16 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 2902726789795065942883758709630075877121387218075900541532488101046425641620841363713101135203105078923420274673725207272352797563864685927520934178570923626966147544049383124182425940362894469445673682096623964689794063181569818045421290273231369 (-480959046233647441983/100000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_45_17 : ReplayLeaf 94 11 := (decodeReplayLeaf 16 2451587999620183326993784190081608753179099610577259209544438566961405146417743427627205730690986703718870985855688740317955739900634402190450570065917442228785579067857312473405328204946863161935654523275547360340483149361236602612617996176065033 (-1201336732004168886723/250000000000000000000:ℚ) true)

private def tree_adv350B2Span11_45 : ChartTree 94 11 :=
  .split 2 false
    (.split 1 false
      (.split 1 true
        (.split 2 true
          (.split 2 true
            (.split 1 true
              (.split 0 true
                (.split 0 false
                  (.split 2 false
                    (.split 1 false
                      (.leaf leaf_adv350B2Span11_45_0)
                      (.leaf leaf_adv350B2Span11_45_1))
                    (.leaf leaf_adv350B2Span11_45_2))
                  (.leaf leaf_adv350B2Span11_45_3))
                (.leaf leaf_adv350B2Span11_45_4))
              (.leaf leaf_adv350B2Span11_45_5))
            (.leaf leaf_adv350B2Span11_45_6))
          (.leaf leaf_adv350B2Span11_45_7))
        (.leaf leaf_adv350B2Span11_45_8))
      (.split 1 true
        (.leaf leaf_adv350B2Span11_45_9)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_45_10)
          (.leaf leaf_adv350B2Span11_45_11))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_adv350B2Span11_45_12)
        (.split 1 true
          (.leaf leaf_adv350B2Span11_45_13)
          (.leaf leaf_adv350B2Span11_45_14)))
      (.split 1 true
        (.leaf leaf_adv350B2Span11_45_15)
        (.split 2 true
          (.leaf leaf_adv350B2Span11_45_16)
          (.leaf leaf_adv350B2Span11_45_17))))

private theorem support_adv350B2Span11_45 : ∀ j, ((model_adv350B2Span11_45.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_45_0_valid : leaf_adv350B2Span11_45_0.Valid model_adv350B2Span11_45 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_45_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_1_valid : leaf_adv350B2Span11_45_1.Valid model_adv350B2Span11_45 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_45_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_2_valid : leaf_adv350B2Span11_45_2.Valid model_adv350B2Span11_45 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_45_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_3_valid : leaf_adv350B2Span11_45_3.Valid model_adv350B2Span11_45 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B2Span11_45_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_4_valid : leaf_adv350B2Span11_45_4.Valid model_adv350B2Span11_45 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B2Span11_45_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_5_valid : leaf_adv350B2Span11_45_5.Valid model_adv350B2Span11_45 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true false).bisect 1 true true) leaf_adv350B2Span11_45_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_6_valid : leaf_adv350B2Span11_45_6.Valid model_adv350B2Span11_45 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 true true) leaf_adv350B2Span11_45_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_7_valid : leaf_adv350B2Span11_45_7.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_45_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_8_valid : leaf_adv350B2Span11_45_8.Valid model_adv350B2Span11_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_adv350B2Span11_45_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_9_valid : leaf_adv350B2Span11_45_9.Valid model_adv350B2Span11_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_45_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_10_valid : leaf_adv350B2Span11_45_10.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_45_10 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_11_valid : leaf_adv350B2Span11_45_11.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_45_11 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_12_valid : leaf_adv350B2Span11_45_12.Valid model_adv350B2Span11_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_adv350B2Span11_45_12 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_13_valid : leaf_adv350B2Span11_45_13.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350B2Span11_45_13 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_14_valid : leaf_adv350B2Span11_45_14.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350B2Span11_45_14 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_15_valid : leaf_adv350B2Span11_45_15.Valid model_adv350B2Span11_45 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350B2Span11_45_15 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_16_valid : leaf_adv350B2Span11_45_16.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B2Span11_45_16 (by decide +kernel)
private theorem leaf_adv350B2Span11_45_17_valid : leaf_adv350B2Span11_45_17.Valid model_adv350B2Span11_45 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_45) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B2Span11_45_17 (by decide +kernel)

private theorem valid_adv350B2Span11_45 : tree_adv350B2Span11_45.Valid model_adv350B2Span11_45 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_45_0_valid,leaf_adv350B2Span11_45_1_valid⟩,leaf_adv350B2Span11_45_2_valid⟩,leaf_adv350B2Span11_45_3_valid⟩,leaf_adv350B2Span11_45_4_valid⟩,leaf_adv350B2Span11_45_5_valid⟩,leaf_adv350B2Span11_45_6_valid⟩,leaf_adv350B2Span11_45_7_valid⟩,leaf_adv350B2Span11_45_8_valid⟩,⟨leaf_adv350B2Span11_45_9_valid,⟨leaf_adv350B2Span11_45_10_valid,leaf_adv350B2Span11_45_11_valid⟩⟩⟩,⟨⟨leaf_adv350B2Span11_45_12_valid,⟨leaf_adv350B2Span11_45_13_valid,leaf_adv350B2Span11_45_14_valid⟩⟩,⟨leaf_adv350B2Span11_45_15_valid,⟨leaf_adv350B2Span11_45_16_valid,leaf_adv350B2Span11_45_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B2Span11_45 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_45.orders model_adv350B2Span11_45.signs := by
    simpa only [model_adv350B2Span11_45,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_45.orders model_adv350B2Span11_45.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_45.orders model_adv350B2Span11_45.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_45.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_41_0_valid
    · exact cap_adv350B2Span11_45_1_valid
    · exact cap_adv350B2Span11_45_2_valid
    · exact cap_adv350B2Span11_45_3_valid
    · exact cap_adv350B2Span11_41_4_valid
    · exact cap_adv350B2Span11_41_5_valid
    · exact cap_adv350B2Span11_45_6_valid
    · exact cap_adv350B2Span11_41_1_valid
    · exact cap_adv350B2Span11_42_0_valid
    · exact cap_adv350B2Span11_45_9_valid
    · exact cap_adv350B2Span11_41_2_valid
  have hExtra : model_adv350B2Span11_45.extra.eval (chartPoint p X)≤model_adv350B2Span11_45.extra.bound := by
    simp only [model_adv350B2Span11_45,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_45.signs i (model_adv350B2Span11_45.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_45 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_45,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_45 valid_adv350B2Span11_45
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_41 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_42 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_43 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_44 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_45 p ha hb X h

#print axioms solution
