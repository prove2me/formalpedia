-- Prove2me | solution 1 for Hlawka350.advCommonp3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:24:44.63386+00:00
-- url     : https://prove2.me/submissions/a4a8a10c-a1db-4245-b295-5611640b567f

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
private def cap_adv350Common_16_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_0_valid : cap_adv350Common_16_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_16_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_1_valid : cap_adv350Common_16_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_16_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_2_valid : cap_adv350Common_16_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_16_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_3_valid : cap_adv350Common_16_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_16_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_4_valid : cap_adv350Common_16_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_16_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_5_valid : cap_adv350Common_16_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_16_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_16_6_valid : cap_adv350Common_16_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_16_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_16 : ChartReplay 64 24 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 768864140452931438643113716746046527459423225339926723412642800306198725592899141774776376169175474356848830400751644568112823417328787637774579714692111035444725776212467091552659013479023632548340503105782847875863008908756604820472844900482050659412491519056473645253955642772819763285402964805653828690795095747799489926873632518693079055015501011602244385252900277647723973676123427277590020198553467224664143873976123834254020079407478363022319646127725868077940959068731387689975622097916881948096529775704008235636587932157432158186299066817994926084629485438841884679355349037458937962095242151587405983345441714 j.val
  caps := ![cap_adv350Common_16_0,cap_adv350Common_16_1,cap_adv350Common_16_2,cap_adv350Common_16_3,cap_adv350Common_16_4,cap_adv350Common_16_5,cap_adv350Common_16_6]
  extra := asRow 0 0

private def leaf_adv350Common_16_0 : ReplayLeaf 24 7 := (decodeReplayLeaf 16 2887385381635548691156170503600603697730545095994918240566636005902671269329520520754820015333079111823143909852410891166435818589519296236434086097562250708208536414368451110846156894686306465280443836690503319293195615644303755501105745012818176 (-2284723956815357856747/500000000000000000000:ℚ) true)
private def leaf_adv350Common_16_1 : ReplayLeaf 24 7 := (decodeReplayLeaf 16 2592924483792210886931191096545198203808213676727169452581765696107168968360645721178198329592063892322369902168326938213690577715726873292208580716782038967889105605986349344731355901518474800846433318443099804310671703638064703408370592902529153 (-1115642889542436123843/250000000000000000000:ℚ) true)
private def leaf_adv350Common_16_2 : ReplayLeaf 24 7 := (decodeReplayLeaf 16 2848899998646652559000113948554376918339372758872019238319478765327540146604632583316116013128016893672369623266634566615949020324029390407080846424047680421172603870052392270685624151658135887699924292921003832208667990973739090990720848873644289 (-2269862805045283858797/500000000000000000000:ℚ) true)
private def leaf_adv350Common_16_3 : ReplayLeaf 24 7 := (decodeReplayLeaf 16 2536828483982109192482765452427032128056832801580872626366370740458692932385530360880040369859923049506078950976395014976238463234986459786153526518455755997207128050442592256770551695850514340154287997042549466178624990243319811430778883496050945 (-2271049610400413313/500000000000000000:ℚ) true)
private def leaf_adv350Common_16_4 : ReplayLeaf 24 7 := (decodeReplayLeaf 16 2705255079134279665673404545260905611488750323563904835004069610484934610273314983325825970713554161464236504293321079445865322499625743846249501075210489886737473510224807335948949335349022184131755786689561546554400619569020200093639823333736707 (-2268998150758918311/500000000000000000:ℚ) true)
private def leaf_adv350Common_16_5 : ReplayLeaf 24 7 := (decodeReplayLeaf 16 2708607605718930112421261863504457532753223852943913884657642019918098715005019754029925837797121860467048717555171520848832161783184823082010879988677405194789607734581709119952617854584483364847666374823024293799550707119844981618224846601289988 (-142611838870996389/31250000000000000:ℚ) true)
private def leaf_adv350Common_16_6 : ReplayLeaf 24 7 := (decodeReplayLeaf 12 6930529327648247698249207438004242906671413092195620298986640937525164854975994471453142843463076056632551621379399781482813598476375583187443956926037244141299322583936368048279224582 (-2290225466412469173093/500000000000000000000:ℚ) true)

private def tree_adv350Common_16 : ChartTree 24 7 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv350Common_16_0)
        (.leaf leaf_adv350Common_16_1))
      (.split 1 true
        (.leaf leaf_adv350Common_16_2)
        (.leaf leaf_adv350Common_16_3)))
    (.split 1 false
      (.split 0 true
        (.leaf leaf_adv350Common_16_4)
        (.leaf leaf_adv350Common_16_5))
      (.leaf leaf_adv350Common_16_6))

private theorem support_adv350Common_16 : ∀ j, ((model_adv350Common_16.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_16_0_valid : leaf_adv350Common_16_0.Valid model_adv350Common_16 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false) leaf_adv350Common_16_0 (by decide +kernel)
private theorem leaf_adv350Common_16_1_valid : leaf_adv350Common_16_1.Valid model_adv350Common_16 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_16_1 (by decide +kernel)
private theorem leaf_adv350Common_16_2_valid : leaf_adv350Common_16_2.Valid model_adv350Common_16 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_16_2 (by decide +kernel)
private theorem leaf_adv350Common_16_3_valid : leaf_adv350Common_16_3.Valid model_adv350Common_16 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true) leaf_adv350Common_16_3 (by decide +kernel)
private theorem leaf_adv350Common_16_4_valid : leaf_adv350Common_16_4.Valid model_adv350Common_16 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_16_4 (by decide +kernel)
private theorem leaf_adv350Common_16_5_valid : leaf_adv350Common_16_5.Valid model_adv350Common_16 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_16_5 (by decide +kernel)
private theorem leaf_adv350Common_16_6_valid : leaf_adv350Common_16_6.Valid model_adv350Common_16 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_16) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true) leaf_adv350Common_16_6 (by decide +kernel)

private theorem valid_adv350Common_16 : tree_adv350Common_16.Valid model_adv350Common_16 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_16_0_valid,leaf_adv350Common_16_1_valid⟩,⟨leaf_adv350Common_16_2_valid,leaf_adv350Common_16_3_valid⟩⟩,⟨⟨leaf_adv350Common_16_4_valid,leaf_adv350Common_16_5_valid⟩,leaf_adv350Common_16_6_valid⟩⟩

theorem middlePrimal_replay_adv350Common_16 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_16.orders model_adv350Common_16.signs := by
    simpa only [model_adv350Common_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_16.orders model_adv350Common_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_16.orders model_adv350Common_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_16.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_16_0_valid
    · exact cap_adv350Common_16_1_valid
    · exact cap_adv350Common_16_2_valid
    · exact cap_adv350Common_16_3_valid
    · exact cap_adv350Common_16_4_valid
    · exact cap_adv350Common_16_5_valid
    · exact cap_adv350Common_16_6_valid
  have hExtra : model_adv350Common_16.extra.eval (chartPoint p X)≤model_adv350Common_16.extra.bound := by
    simp only [model_adv350Common_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_16.signs i (model_adv350Common_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_16 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_16 valid_adv350Common_16
private def cap_adv350Common_17_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_17_6_valid : cap_adv350Common_17_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_17_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_17_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_17_7_valid : cap_adv350Common_17_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_17_7) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_17_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_17_8_valid : cap_adv350Common_17_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_17_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_17 : ChartReplay 64 72 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 5120367320087816994288670893829790766260140822167717419482258130206766254201655172600402776364201946424035811105182522048692342708477509607261121061055157795809820999459704358901033448253714590386319529222140206325432600090067734614216560094648009850834204694740131433143275628135296482238130320629095059317535235369837770461340325360017023482215462750012554821140510495467760675700909750203074871720580237971888455593893861029182518828725842894680231740996121301676978942804907146491047254839952558209664731525436603546147387641237922800046058753008450240525693885067097848785387313426100572394350338531059189649170514316589668388419020840597810346122439480563252121504540777736323855624786459446379474875048295333608491760735932243645099526281321679463614195432526903087727122551020294195967203709251335463516571577493457044056280292038102374936856630106857937714593249731464746245695929602330158738873994243156055248471028217759997638063248309530456017772556865562075317953096387713965182889579359956155844191967892452364533424099358636734823891528566333898786858771558669881986166722213975842159358090867234456230376041350993892153467284280266653072246827221519279797716632432136012089592195631010001850899956704385132628135624963621672597480152566411987117775887507560815858449182673900623382356801243379272327628516653264537630284869824814877122167258848227016807617457199541762668566806915129208434674893144357143756016808257326811663650974983946002621717889384978505753461162477165143243978426508312614749399060013432587385158619624436353252047789498653485495806895673504532035936821623248860400293581527399352454050129557606895645483451648392176471162789000570353053959478778986701041923449117372125710675484135598115955583812939582809670927531778948678657934604153044681488114017472665354319732468470678631428625640469047057055828636251002519794617460282 j.val
  caps := ![cap_adv350Common_16_0,cap_adv350Common_16_2,cap_adv350Common_16_5,cap_adv350Common_16_1,cap_adv350Common_16_3,cap_adv350Common_16_4,cap_adv350Common_17_6,cap_adv350Common_17_7,cap_adv350Common_17_8,cap_adv350Common_16_6]
  extra := asRow 0 0

private def leaf_adv350Common_17_0 : ReplayLeaf 72 10 := (decodeReplayLeaf 12 2269401080280006161951303018025432431567562490378955134466039654992800281599897470169317151883506293873431245549145178439546861266407752217880067103927169883196492429965715718506905856 (-8767882629476469603/1953125000000000000:ℚ) true)
private def leaf_adv350Common_17_1 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 276197311217985032638527718892209914893784547607158923642698670541410953660387596544932581126278917173760352758068628902384647709597233799621828372599020179276421379330636776229021710307255865210052908637907886998085182053394583360619660470214912 (-278614415141413857021/62500000000000000000:ℚ) true)
private def leaf_adv350Common_17_2 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 159088406314541901790770930055971831821999012798731174289562068748964056861002879616092645988921248556015271810111736278959610515383828506815462997463172566814138732325426135919226523388454707043698971556177712234554715618873526601455218937421953 (-1144917227527688365179/250000000000000000000:ℚ) true)
private def leaf_adv350Common_17_3 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 322647741634681151603230408954235553040510319838205977642454476713981721137818064509281655554782545251158078945026964748799913456966966896095493436803679217387217959374897041714744075213995386862272531356524206811963616585656754203045180643328128 (-2298593669128199299077/500000000000000000000:ℚ) true)
private def leaf_adv350Common_17_4 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 404266191812984411469873643155253380509158356378155991825137855890983155266342673941279962303100343569520922672931103479273848237616405638488346088824077471573574036037730832528055937457166874515366176578934252133614028506933878418305437885767810 (-548595665139895934337/125000000000000000000:ℚ) true)
private def leaf_adv350Common_17_5 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 3097944008310390365946640621832016686819703661492388654441301512244196763809720215273162540754924419403309280498951358280207057705706568188566351885093499902938195239023597949559539865430797199584067616292497740682591969284617774284989089990148352 (-1148510821225351671/250000000000000000:ℚ) true)
private def leaf_adv350Common_17_6 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 1007344598891564915777553245127454983327885234360011741022925049131676607324621487214645736030969774741798285874328196964010178814801820077012926051230924208931665588434192326497661440484869710149772101873718240537591850688375477812592017577582848 (-1144166806731021886257/250000000000000000000:ℚ) true)
private def leaf_adv350Common_17_7 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 551808435526718604732592797660963119957430599541340488840095384623876458140480189355973708746762257670491400546158800530406131928314766907021136929586254395758648646506740444332452072194824336389967253958970760330393621798456341112680208828551424 (-574305869494131820557/125000000000000000000:ℚ) true)
private def leaf_adv350Common_17_8 : ReplayLeaf 72 10 := (decodeReplayLeaf 15 135459873972668781390399317652688139765059704539373580185448797611186586254755715276747374387874852732198232730222760220368668491274381339911691682327470353664011002117678297668821674581103037793592561258003405994021974638758334592 (-579028528122484992111/125000000000000000000:ℚ) true)
private def leaf_adv350Common_17_9 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 76165265343493154158309450582045782279913384966256530062500094550737950311122552002908636888238005134175933531307237504937196594333414128130418279809413168786955490002763415284635368579125466654572153105503860340883401159305249390441111657013378 (-2225685256016308438743/500000000000000000000:ℚ) true)
private def leaf_adv350Common_17_10 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 322647741634681698634738890216295677523495565111816621259833534756434241416081157828722839156600565129839076343496897012551274760381645572296101324683177896863695996651781438620843204444829564582063966171760729577290376017763100680394127195603204 (-2298496154729248447023/500000000000000000000:ℚ) true)
private def leaf_adv350Common_17_11 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 405027178960136825007315089366372532047824352952077887433185640290935200018646815595759306837820550086661143499081717580390871968744937723963547409982120705172681781993695501683131259826765986356016504465979677195049693416125143258528406616244484 (-1097219860631688249/250000000000000000:ℚ) true)
private def leaf_adv350Common_17_12 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 1271550709639210612222734960082507889493320608899073529623601693689047146786217445446490768442140605096024532530218130411393849733055216350504462403860579117624340956599776111969097338525456597049594634755394382313092382687315456551825828418596992 (-72306792066086359659/15625000000000000000:ℚ) true)
private def leaf_adv350Common_17_13 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 3092950082251065522312759068943795496662515069071114546502704962518669124835258011111112088161168416879697653110695041828285482211322014201452951435326602662613071680714859556960818807149460495374678232881957982446354694342050091626829572908089605 (-2297080324562333097/500000000000000000:ℚ) true)
private def leaf_adv350Common_17_14 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 1152710595441699758222023630479295330384437673719569872386381185498142265574912198120750267895561870681885974388659225113279628640536542544508825374115371397691335805525564994018275089913619737798901834693328679613567121985469199241901325982998790 (-1144170110884966495791/250000000000000000000:ℚ) true)
private def leaf_adv350Common_17_15 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 587964233066989667565446165556946351429996316924170435469818378934435460047911212485431392460977944239463072048576242485145739888739828136394571199947040199783255650235556596402900077761972661851195827994729784664724234128690412615675444134490375 (-287163237370551384663/62500000000000000000:ℚ) true)
private def leaf_adv350Common_17_16 : ReplayLeaf 72 10 := (decodeReplayLeaf 15 135372779065078767442546507170020353374177830554126811780234798677471485567047775890206506014323802305982338976004200093416697374019903164970560855210817155374325874060392756500062708971190292709158675632379479603937801569856262405 (-463193108605963686759/100000000000000000000:ℚ) true)
private def leaf_adv350Common_17_17 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 85755823617828978560191996275120796661079940405630430366231165451419839418883906412326215622540229941263440039746431221399448563694812807633851175379625746003176750540238948257002439831538447900248327994546848846362180608076849428772577170485509 (-2225524417678518519897/500000000000000000000:ℚ) true)
private def leaf_adv350Common_17_18 : ReplayLeaf 72 10 := (decodeReplayLeaf 16 1743279364646364061283522798929446923415504692762318607879888960590177544330463655035393671860105584042493925304800002974958949389752815231986452742806527585572237836129953544089991112453770977018150188360060399116411080553654631491583096443666693 (-566734844223128724291/125000000000000000000:ℚ) true)
private def leaf_adv350Common_17_19 : ReplayLeaf 72 10 := (decodeReplayLeaf 13 19025655473491383163308822485843707718502960653764394913012686622373168290796288261073626076202677128125201524467090259476099793968072733497003647646990523555489651721787606993886124804717386700480773 (-2235928536395574731139/500000000000000000000:ℚ) true)

private def tree_adv350Common_17 : ChartTree 72 10 :=
  .split 0 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350Common_17_0)
          (.leaf leaf_adv350Common_17_1))
        (.leaf leaf_adv350Common_17_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_17_3)
          (.leaf leaf_adv350Common_17_4))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_17_5)
              (.split 1 false
                (.leaf leaf_adv350Common_17_6)
                (.leaf leaf_adv350Common_17_7)))
            (.leaf leaf_adv350Common_17_8))
          (.leaf leaf_adv350Common_17_9))))
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.leaf leaf_adv350Common_17_10)
          (.leaf leaf_adv350Common_17_11))
        (.leaf leaf_adv350Common_17_12))
      (.split 1 false
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_17_13)
              (.split 0 false
                (.leaf leaf_adv350Common_17_14)
                (.leaf leaf_adv350Common_17_15)))
            (.leaf leaf_adv350Common_17_16))
          (.leaf leaf_adv350Common_17_17))
        (.split 1 true
          (.leaf leaf_adv350Common_17_18)
          (.leaf leaf_adv350Common_17_19))))

private theorem support_adv350Common_17 : ∀ j, ((model_adv350Common_17.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_17_0_valid : leaf_adv350Common_17_0.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350Common_17_0 (by decide +kernel)
private theorem leaf_adv350Common_17_1_valid : leaf_adv350Common_17_1.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_17_1 (by decide +kernel)
private theorem leaf_adv350Common_17_2_valid : leaf_adv350Common_17_2.Valid model_adv350Common_17 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350Common_17_2 (by decide +kernel)
private theorem leaf_adv350Common_17_3_valid : leaf_adv350Common_17_3.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv350Common_17_3 (by decide +kernel)
private theorem leaf_adv350Common_17_4_valid : leaf_adv350Common_17_4.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv350Common_17_4 (by decide +kernel)
private theorem leaf_adv350Common_17_5_valid : leaf_adv350Common_17_5.Valid model_adv350Common_17 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_17_5 (by decide +kernel)
private theorem leaf_adv350Common_17_6_valid : leaf_adv350Common_17_6.Valid model_adv350Common_17 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv350Common_17_6 (by decide +kernel)
private theorem leaf_adv350Common_17_7_valid : leaf_adv350Common_17_7.Valid model_adv350Common_17 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true) leaf_adv350Common_17_7 (by decide +kernel)
private theorem leaf_adv350Common_17_8_valid : leaf_adv350Common_17_8.Valid model_adv350Common_17 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_adv350Common_17_8 (by decide +kernel)
private theorem leaf_adv350Common_17_9_valid : leaf_adv350Common_17_9.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350Common_17_9 (by decide +kernel)
private theorem leaf_adv350Common_17_10_valid : leaf_adv350Common_17_10.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350Common_17_10 (by decide +kernel)
private theorem leaf_adv350Common_17_11_valid : leaf_adv350Common_17_11.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_17_11 (by decide +kernel)
private theorem leaf_adv350Common_17_12_valid : leaf_adv350Common_17_12.Valid model_adv350Common_17 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_adv350Common_17_12 (by decide +kernel)
private theorem leaf_adv350Common_17_13_valid : leaf_adv350Common_17_13.Valid model_adv350Common_17 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_17_13 (by decide +kernel)
private theorem leaf_adv350Common_17_14_valid : leaf_adv350Common_17_14.Valid model_adv350Common_17 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_17_14 (by decide +kernel)
private theorem leaf_adv350Common_17_15_valid : leaf_adv350Common_17_15.Valid model_adv350Common_17 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_17_15 (by decide +kernel)
private theorem leaf_adv350Common_17_16_valid : leaf_adv350Common_17_16.Valid model_adv350Common_17 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_adv350Common_17_16 (by decide +kernel)
private theorem leaf_adv350Common_17_17_valid : leaf_adv350Common_17_17.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_adv350Common_17_17 (by decide +kernel)
private theorem leaf_adv350Common_17_18_valid : leaf_adv350Common_17_18.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_17_18 (by decide +kernel)
private theorem leaf_adv350Common_17_19_valid : leaf_adv350Common_17_19.Valid model_adv350Common_17 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_17) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 1 true true) leaf_adv350Common_17_19 (by decide +kernel)

private theorem valid_adv350Common_17 : tree_adv350Common_17.Valid model_adv350Common_17 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_17_0_valid,leaf_adv350Common_17_1_valid⟩,leaf_adv350Common_17_2_valid⟩,⟨⟨leaf_adv350Common_17_3_valid,leaf_adv350Common_17_4_valid⟩,⟨⟨⟨leaf_adv350Common_17_5_valid,⟨leaf_adv350Common_17_6_valid,leaf_adv350Common_17_7_valid⟩⟩,leaf_adv350Common_17_8_valid⟩,leaf_adv350Common_17_9_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_17_10_valid,leaf_adv350Common_17_11_valid⟩,leaf_adv350Common_17_12_valid⟩,⟨⟨⟨⟨leaf_adv350Common_17_13_valid,⟨leaf_adv350Common_17_14_valid,leaf_adv350Common_17_15_valid⟩⟩,leaf_adv350Common_17_16_valid⟩,leaf_adv350Common_17_17_valid⟩,⟨leaf_adv350Common_17_18_valid,leaf_adv350Common_17_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_17 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_17.orders model_adv350Common_17.signs := by
    simpa only [model_adv350Common_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_17.orders model_adv350Common_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_17.orders model_adv350Common_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_17.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_16_0_valid
    · exact cap_adv350Common_16_2_valid
    · exact cap_adv350Common_16_5_valid
    · exact cap_adv350Common_16_1_valid
    · exact cap_adv350Common_16_3_valid
    · exact cap_adv350Common_16_4_valid
    · exact cap_adv350Common_17_6_valid
    · exact cap_adv350Common_17_7_valid
    · exact cap_adv350Common_17_8_valid
    · exact cap_adv350Common_16_6_valid
  have hExtra : model_adv350Common_17.extra.eval (chartPoint p X)≤model_adv350Common_17.extra.bound := by
    simp only [model_adv350Common_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_17.signs i (model_adv350Common_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_17 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_17 valid_adv350Common_17
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,false]],![![true,true,true],![true,true,true],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_16 p ha hb X h
  · exact middlePrimal_replay_adv350Common_17 p ha hb X h

#print axioms solution
