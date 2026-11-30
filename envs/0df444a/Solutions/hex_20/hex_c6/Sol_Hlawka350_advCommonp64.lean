-- Prove2me | solution 1 for Hlawka350.advCommonp64
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:43:14.260966+00:00
-- url     : https://prove2.me/submissions/74051b89-e0ab-44db-b4bc-94934711dabe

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
private def cap_adv350Common_274_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_0_valid : cap_adv350Common_274_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_1_valid : cap_adv350Common_274_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_2_valid : cap_adv350Common_274_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_3_valid : cap_adv350Common_274_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_4_valid : cap_adv350Common_274_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_5_valid : cap_adv350Common_274_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_6_valid : cap_adv350Common_274_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_7_valid : cap_adv350Common_274_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_8_valid : cap_adv350Common_274_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_9_valid : cap_adv350Common_274_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_9) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_274_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_274_10_valid : cap_adv350Common_274_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_274_10) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_274 : ChartReplay 64 68 11 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 100100332497007554968650416022976160790296344384679993113383466374402108861632028056003549596150920553147881659694667948414422243407268867597655039907266985772115154770882321061137205045502894775487257886360486356276591784201604539039713349751392834062899877529010343069967996109584754899228067686701120005785390377694458713945908036488506476919271962565310245874277064045618927662626142159869027410581068010900720804875169806030979974314035670713332673552981940273169986573387595806343260071468074462332447924577314506481928334223950311939085039870580193541179837675865570421273365405440377804271746264963786379300040465264368605640294246427003510028759567074595721447026371263489455552963764650474822113540897599876515322562860505927370362353119383088613455691054611473501725142924315357077538666944936217305219822580370291972685029613594654041342660178273759375940661173186131956183902863504697244313610725078453747630755546405409975674186486036520472372968724188807329892869302304978654149971397521171988810979123970270587238308437363369059709457458523138900658494475168098481296027094098894438028508325719522828593420138389946103718748821746772321515307584265259234145698349242556794265345399765948321888057713037530544643826959235337679173377352818338377981248095209691504387199352566148444757073519507264465091083045286599210562148971349274057830627331190440228018360982303321792867894284648708752276479151940782728934314115350411696347720544557563417729186929831120548798314009385991894821502903151308877179863605682297267958292293813523085492913588592654707901137511952463327325281379724317582922569833366727116046761422772833802066802562580970680997391096769461596303714818919917860705711762810896288145382963044311230717714946765340675014267710700524 j.val
  caps := ![cap_adv350Common_274_0,cap_adv350Common_274_1,cap_adv350Common_274_2,cap_adv350Common_274_3,cap_adv350Common_274_4,cap_adv350Common_274_5,cap_adv350Common_274_6,cap_adv350Common_274_7,cap_adv350Common_274_8,cap_adv350Common_274_9,cap_adv350Common_274_10]
  extra := asRow 0 0

private def leaf_adv350Common_274_0 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2292509700233596563550969495856952481927849005253560210400406504008477593236700092083761314977154461516216848039589579932098360336383848787571166213195428962396911842893946786075056523104457224314674650099244742370055652086177132574097378831958149 (-1159430439058073515761/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_1 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2770734980865159700614321395319991173534073553099602620427908527482815670319551303929046335919075110990975837469910252251348632736581088444820444179145440586714203355732838306976535606245645808509211987668736311661406831174020306325204592821698695 (-573183418860604836657/125000000000000000000:ℚ) true)
private def leaf_adv350Common_274_2 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2538561672842961364471004038609695135691495512576547175751057227208082079794629374709215996845756879897216577374420391848111880052295667072060502490120986694532446924893184890957468229322915947396055198938858380849334642118536562633182985576091777 (-144632813875847671851/31250000000000000000:ℚ) true)
private def leaf_adv350Common_274_3 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2690228239765020193000560370106725153333636596368080050266893713890112141197802318878886088737964138198007267209570828090001969874853891660619120061214890753157327442741133148234983794071525613317724562088856721838791455651750925469704232868348161 (-1155387867758776869729/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_4 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 1504719896035731840804907734109549481494689713328398144657758756559316910516649182175524348924681138948795698529203525349535353085231736041183523584179562127017090735582493744819280223438707181934104734480703167678195483356569203938176810459783426 (-1156912286532816665277/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_5 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 3899815773394830242480202716551931357392247004172883698740929240033524513112930327342902665110130135775136129999884954958318421451187304746892711049621598808357245452826606675814257731455515398112615811818968864367990575355475014197728178244370561 (-1122919962455536939743/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_6 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2438067949184234835173295844905126217590135313082404195263388373146206855005391420544328258740427602008747378723213354207009055098316305170916122798036339963270468782832266869176540892333908764442755073004503668682682899134522698731655665747591425 (-1151269084213220881701/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_7 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 984081511444993222390920450648775613975570780867790043575251707037062352509554392412992704765869634904958976113540469571692552425716261370183278306169130536952562682294768915632442182635325372803886511104824927881548081276195776458892955061346565 (-577495487815897705323/125000000000000000000:ℚ) true)
private def leaf_adv350Common_274_8 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 1717667495162741384427239460124393254537624223325633702463686128031424186362254032412024936158140121858034353812175604079558370480453391543498442802350439838648883699097196339602316002323046238374612551329880498348859961105729851010734089173749893 (-1155434924765809327767/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_9 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2367002465347768577918189821874570394969278958295289462137598650187987510174589438014889358549968424427534761880980355812825090925070879300956351936941191714161652854419523980095372261807119998713237835831622138094510381033613124672677957499793543 (-1138322092118287274121/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_10 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2815728840832242688597018935640947186164469817616232719994284519619472733640372449637592990842030035216230120146519005223540442257660776974897575937185780254969218914850905024546884452145452859010663977283181839175197349752614422672104430625640577 (-2279734730051791203273/500000000000000000000:ℚ) true)
private def leaf_adv350Common_274_11 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2171353753367228872417967249320327769561864101613759382927825849828890707926375360210381704483885758272352603152535415435859331043727769092206254729444378094522083520822685841858143111896840974701584738305143709071615508094862783432290887516913921 (-2311399077259300648539/500000000000000000000:ℚ) true)
private def leaf_adv350Common_274_12 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 1227509281764911811551275205912030352708668544295432737490517384962920003327311666651334964034356243957478400386006504252436764003942016867824683999020111972950353349019159699755121370981050352292525249504268474405492343195499455702224030098985218 (-2294684357389668514701/500000000000000000000:ℚ) true)
private def leaf_adv350Common_274_13 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 1563282383965783755087722879695653684776485951177758033184080494209356499656963010406378420341400005997275319538298992845185869016195441426969483709313026046163687569728219156633079150610701669583560498299692806663884072907491988787280330455351554 (-1148711066115566791917/250000000000000000000:ℚ) true)
private def leaf_adv350Common_274_14 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 2550466683298789666934892969814022725400997541771312645705481475277732561025041458496330500121972086413188833033268464400382612708871715789882553807220039781796294424905711384454825178418381794017299834360709036111630722927520374531029946185658497 (-11346482655355752843/2500000000000000000:ℚ) true)
private def leaf_adv350Common_274_15 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 1301425185489846002855849381857570101243648861238474096225247330049032293480923697462292494965325447142771642053041763950396144694115241036470435590065499490472703194020500055186065928374137330960341278815847237896380899119115830548352034526277762 (-57651325596872193879/12500000000000000000:ℚ) true)
private def leaf_adv350Common_274_16 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 737276938800379580684817152814553418839914404969938716581457991169229980120919630592589627094931979348458111803418225698374905296654601191064920120355118684535628902671536733132325829062612264773328511887113952465565357689637069974038508765024513 (-2281808531153157874221/500000000000000000000:ℚ) true)
private def leaf_adv350Common_274_17 : ReplayLeaf 68 11 := (decodeReplayLeaf 16 731792054131502179921921205140990612238119947103591081980124609377013292766820471671853177965907858825742402675409639557847140522866261166338215355566449407103017165280614337141344382654739754986218397214208255616710161241570337876416594670719106 (-578593109795826963771/125000000000000000000:ℚ) true)

private def tree_adv350Common_274 : ChartTree 68 11 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_adv350Common_274_0)
      (.split 1 true
        (.leaf leaf_adv350Common_274_1)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_274_2)
            (.split 0 true
              (.leaf leaf_adv350Common_274_3)
              (.leaf leaf_adv350Common_274_4)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_274_5)
              (.leaf leaf_adv350Common_274_6))
            (.leaf leaf_adv350Common_274_7)))))
    (.split 1 false
      (.leaf leaf_adv350Common_274_8)
      (.split 1 true
        (.leaf leaf_adv350Common_274_9)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_274_10)
            (.split 0 true
              (.leaf leaf_adv350Common_274_11)
              (.split 1 false
                (.leaf leaf_adv350Common_274_12)
                (.leaf leaf_adv350Common_274_13))))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_274_14)
              (.split 1 true
                (.leaf leaf_adv350Common_274_15)
                (.leaf leaf_adv350Common_274_16)))
            (.leaf leaf_adv350Common_274_17)))))

private theorem support_adv350Common_274 : ∀ j, ((model_adv350Common_274.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_274_0_valid : leaf_adv350Common_274_0.Valid model_adv350Common_274 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_adv350Common_274_0 (by decide +kernel)
private theorem leaf_adv350Common_274_1_valid : leaf_adv350Common_274_1.Valid model_adv350Common_274 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_274_1 (by decide +kernel)
private theorem leaf_adv350Common_274_2_valid : leaf_adv350Common_274_2.Valid model_adv350Common_274 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_274_2 (by decide +kernel)
private theorem leaf_adv350Common_274_3_valid : leaf_adv350Common_274_3.Valid model_adv350Common_274 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_274_3 (by decide +kernel)
private theorem leaf_adv350Common_274_4_valid : leaf_adv350Common_274_4.Valid model_adv350Common_274 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_274_4 (by decide +kernel)
private theorem leaf_adv350Common_274_5_valid : leaf_adv350Common_274_5.Valid model_adv350Common_274 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_274_5 (by decide +kernel)
private theorem leaf_adv350Common_274_6_valid : leaf_adv350Common_274_6.Valid model_adv350Common_274 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_adv350Common_274_6 (by decide +kernel)
private theorem leaf_adv350Common_274_7_valid : leaf_adv350Common_274_7.Valid model_adv350Common_274 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_adv350Common_274_7 (by decide +kernel)
private theorem leaf_adv350Common_274_8_valid : leaf_adv350Common_274_8.Valid model_adv350Common_274 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv350Common_274_8 (by decide +kernel)
private theorem leaf_adv350Common_274_9_valid : leaf_adv350Common_274_9.Valid model_adv350Common_274 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_274_9 (by decide +kernel)
private theorem leaf_adv350Common_274_10_valid : leaf_adv350Common_274_10.Valid model_adv350Common_274 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_274_10 (by decide +kernel)
private theorem leaf_adv350Common_274_11_valid : leaf_adv350Common_274_11.Valid model_adv350Common_274 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_274_11 (by decide +kernel)
private theorem leaf_adv350Common_274_12_valid : leaf_adv350Common_274_12.Valid model_adv350Common_274 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_274_12 (by decide +kernel)
private theorem leaf_adv350Common_274_13_valid : leaf_adv350Common_274_13.Valid model_adv350Common_274 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv350Common_274_13 (by decide +kernel)
private theorem leaf_adv350Common_274_14_valid : leaf_adv350Common_274_14.Valid model_adv350Common_274 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_274_14 (by decide +kernel)
private theorem leaf_adv350Common_274_15_valid : leaf_adv350Common_274_15.Valid model_adv350Common_274 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_274_15 (by decide +kernel)
private theorem leaf_adv350Common_274_16_valid : leaf_adv350Common_274_16.Valid model_adv350Common_274 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_274_16 (by decide +kernel)
private theorem leaf_adv350Common_274_17_valid : leaf_adv350Common_274_17.Valid model_adv350Common_274 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_274) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_adv350Common_274_17 (by decide +kernel)

private theorem valid_adv350Common_274 : tree_adv350Common_274.Valid model_adv350Common_274 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_274_0_valid,⟨leaf_adv350Common_274_1_valid,⟨⟨leaf_adv350Common_274_2_valid,⟨leaf_adv350Common_274_3_valid,leaf_adv350Common_274_4_valid⟩⟩,⟨⟨leaf_adv350Common_274_5_valid,leaf_adv350Common_274_6_valid⟩,leaf_adv350Common_274_7_valid⟩⟩⟩⟩,⟨leaf_adv350Common_274_8_valid,⟨leaf_adv350Common_274_9_valid,⟨⟨leaf_adv350Common_274_10_valid,⟨leaf_adv350Common_274_11_valid,⟨leaf_adv350Common_274_12_valid,leaf_adv350Common_274_13_valid⟩⟩⟩,⟨⟨leaf_adv350Common_274_14_valid,⟨leaf_adv350Common_274_15_valid,leaf_adv350Common_274_16_valid⟩⟩,leaf_adv350Common_274_17_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_274 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_274.orders model_adv350Common_274.signs := by
    simpa only [model_adv350Common_274,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_274.orders model_adv350Common_274.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_274.orders model_adv350Common_274.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_274.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_274_0_valid
    · exact cap_adv350Common_274_1_valid
    · exact cap_adv350Common_274_2_valid
    · exact cap_adv350Common_274_3_valid
    · exact cap_adv350Common_274_4_valid
    · exact cap_adv350Common_274_5_valid
    · exact cap_adv350Common_274_6_valid
    · exact cap_adv350Common_274_7_valid
    · exact cap_adv350Common_274_8_valid
    · exact cap_adv350Common_274_9_valid
    · exact cap_adv350Common_274_10_valid
  have hExtra : model_adv350Common_274.extra.eval (chartPoint p X)≤model_adv350Common_274.extra.bound := by
    simp only [model_adv350Common_274,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_274.signs i (model_adv350Common_274.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_274 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_274,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_274 valid_adv350Common_274

private def model_adv350Common_275 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_275_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3681111255447627063978839161980763403679865623459598055696611705858418651019067151571329717762142067176450019431564261726056004471817403164790367476900400028733040450689917539695819895967201773191642686590437552846004156461881364324144719659991041 (-2275301655205855821821/500000000000000000000:ℚ) true)

private def tree_adv350Common_275 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_275_0

private theorem support_adv350Common_275 : ∀ j, ((model_adv350Common_275.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_275_0_valid : leaf_adv350Common_275_0.Valid model_adv350Common_275 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_275) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_275_0 (by decide +kernel)

private theorem valid_adv350Common_275 : tree_adv350Common_275.Valid model_adv350Common_275 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_275_0_valid

theorem middlePrimal_replay_adv350Common_275 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_275.orders model_adv350Common_275.signs := by
    simpa only [model_adv350Common_275,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_275.orders model_adv350Common_275.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_275.orders model_adv350Common_275.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_275.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_275.extra.eval (chartPoint p X)≤model_adv350Common_275.extra.bound := by
    simp only [model_adv350Common_275,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_275.signs i (model_adv350Common_275.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_275 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_275,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_275 valid_adv350Common_275

private def model_adv350Common_276 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_276_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3639442364411796118658268233688768254914838545044095739799133281127289848870618394588409457261915218676530415702480049086931199445009316035789946754759398676922839952326206066507655717144339636155396537280742585768209275667382444662756922125623297 (-1137650831775156270357/250000000000000000000:ℚ) true)

private def tree_adv350Common_276 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_276_0

private theorem support_adv350Common_276 : ∀ j, ((model_adv350Common_276.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_276_0_valid : leaf_adv350Common_276_0.Valid model_adv350Common_276 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_276) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_276_0 (by decide +kernel)

private theorem valid_adv350Common_276 : tree_adv350Common_276.Valid model_adv350Common_276 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_276_0_valid

theorem middlePrimal_replay_adv350Common_276 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_276.orders model_adv350Common_276.signs := by
    simpa only [model_adv350Common_276,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_276.orders model_adv350Common_276.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_276.orders model_adv350Common_276.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_276.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_276.extra.eval (chartPoint p X)≤model_adv350Common_276.extra.bound := by
    simp only [model_adv350Common_276,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_276.signs i (model_adv350Common_276.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_276 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_276,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_276 valid_adv350Common_276

private def model_adv350Common_277 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_277_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3461397262627921480711663135541339518713659585915369386198158349753587812388756733060854648756503586248475144655678355852913046660956789201859299764662849438190856252402079636869328978087056371023078468511184175685861546381055175610514422241841186 (-2275301665205855821821/500000000000000000000:ℚ) true)

private def tree_adv350Common_277 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_277_0

private theorem support_adv350Common_277 : ∀ j, ((model_adv350Common_277.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_277_0_valid : leaf_adv350Common_277_0.Valid model_adv350Common_277 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_277) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_277_0 (by decide +kernel)

private theorem valid_adv350Common_277 : tree_adv350Common_277.Valid model_adv350Common_277 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_277_0_valid

theorem middlePrimal_replay_adv350Common_277 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_277.orders model_adv350Common_277.signs := by
    simpa only [model_adv350Common_277,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_277.orders model_adv350Common_277.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_277.orders model_adv350Common_277.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_277.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_277.extra.eval (chartPoint p X)≤model_adv350Common_277.extra.bound := by
    simp only [model_adv350Common_277,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_277.signs i (model_adv350Common_277.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_277 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_277,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_277 valid_adv350Common_277

private def model_adv350Common_278 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_278_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 3461397262627921480711663135541339518713659585915369386198158349753587812388756733060854648756503586248475144655678355852913046660956789201859299764662849438190856252402079636869328978087056371023078468511184175685861546381055175610514422241841186 (-2275301659134005040741/500000000000000000000:ℚ) true)

private def tree_adv350Common_278 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_278_0

private theorem support_adv350Common_278 : ∀ j, ((model_adv350Common_278.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_278_0_valid : leaf_adv350Common_278_0.Valid model_adv350Common_278 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_278) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_278_0 (by decide +kernel)

private theorem valid_adv350Common_278 : tree_adv350Common_278.Valid model_adv350Common_278 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_278_0_valid

theorem middlePrimal_replay_adv350Common_278 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_278.orders model_adv350Common_278.signs := by
    simpa only [model_adv350Common_278,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_278.orders model_adv350Common_278.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_278.orders model_adv350Common_278.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_278.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_278.extra.eval (chartPoint p X)≤model_adv350Common_278.extra.bound := by
    simp only [model_adv350Common_278,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_278.signs i (model_adv350Common_278.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_278 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_278,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_278 valid_adv350Common_278
private def model_adv350Common_279 : ChartReplay 64 33 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 87556247238562433794011065410523459000972488429274223774947605890500709604251209993878185343284233150311556549540114002685786213351943358634240233271509252639998107273436959613236602936409051341178616380420349812406587185080103399963193532367211500396664794296160483501014642050268527696708754612988999548057566981631826969831256215824179395077966764389072549889209732835899970619045336264141487358864606556004195062725771150986579877981696820245408498184418695430925365830654466464296206917273385180399788376851037463209473979084445958833101064305575543192911092249863496811610347533770820373450300158009687363553195332686394914380803702800803559541900891180723121521467420931579998013583416240104152054038773159670734741892609684248269132336237981239615122155931946998734533471578574715148400095443337545098979481608991661996001292343315408187812887215 j.val
  caps := ![cap_adv350Common_274_0,cap_adv350Common_274_1,cap_adv350Common_274_2,cap_adv350Common_274_3,cap_adv350Common_274_4,cap_adv350Common_274_6]
  extra := asRow 0 0

private def leaf_adv350Common_279_0 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2867882637578218037198785347407581511590847021408019545668883689787366031300289854144817989806488132599831538425275455863093545684458395966100787512597235314465049724204120712820025460047188243576834388717408205276143679217440410437276702610772097 (-231474134649373795629/50000000000000000000:ℚ) true)
private def leaf_adv350Common_279_1 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3059077793137810516311994077350435396290685694313723101941529818234296205817776384979572927238919858828032590913102130168239024770709336829762314467766342021394658167757686835374659029940569886324338217828597267489568177145535206249565201770119299 (-289096194292238907189/62500000000000000000:ℚ) true)
private def leaf_adv350Common_279_2 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1924110263881956810758826787988145543610369989560234151067172337178748542116834066233945954934294603558411941227789925392779213979716615344442238488884800727804642707250066813654216697879230959691094736290804779595615915681325293781001700264018178 (-2314849028486932554669/500000000000000000000:ℚ) true)
private def leaf_adv350Common_279_3 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 2154367299162643514640636653889489699351466938955239161471018344551125197709083114216665535331977898825817431500328869626398525767939633865166132612204018390335672996085621172938870203201632637591564442493343898198165389073503039846533133551468802 (-1144259994485649121527/250000000000000000000:ℚ) true)
private def leaf_adv350Common_279_4 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1519532942192237664636535351991865687833377400844344319981195837641978441828011301842926604861810458848503973839185671896239015716573455167902284798357257589557377879977051424378959781478291071423513449551170309668688623739247062167391600395657474 (-2313708153992371727889/500000000000000000000:ℚ) true)
private def leaf_adv350Common_279_5 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 695095470201951420210999067013486661025324451669379458017374837307871011153162314678050996839296934538130703015253388516240296015638491625805309627825733968818377084166144595056070508300941765763359189488401200938570784232654286935536162078556418 (-1145399863139998011129/250000000000000000000:ℚ) true)
private def leaf_adv350Common_279_6 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 3864218604391832992958459649389178894161976020274966044096132827490460972429785531198287645356211276796015759679709372513951007540950364838591541898637948644134227326072749616515538787536577059324744232081866893660405448836210765745949467072544897 (-284037243460315944567/62500000000000000000:ℚ) true)
private def leaf_adv350Common_279_7 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1861271130288879265612521107797569728012004458363421101332571364361265383031854502018422758301533625430515478292008562981010591546504216409683746476314953390508315183064111506435023167479258288533772704069221296604795875878019670798575478452592898 (-1151137788359475393651/250000000000000000000:ℚ) true)
private def leaf_adv350Common_279_8 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 1644332021256644122187145382706717725952509453469717811260407109112192331038552521394917654906290370631381246891488936899986745449577512837557210795866548840441036597270807362516380436485884096879021658955650157555545730357733815284709199536214274 (-289892422156524253407/62500000000000000000:ℚ) true)
private def leaf_adv350Common_279_9 : ReplayLeaf 33 6 := (decodeReplayLeaf 16 698994357219196150639829960713165526857744247117453966981349002334763982630848949392452433684735811536409092675285126086185613133402423668975020800534750928081153081138855083201243026129042038627777388563618109702427542154826933230450409892577538 (-143176797911716428849/31250000000000000000:ℚ) true)

private def tree_adv350Common_279 : ChartTree 33 6 :=
  .split 0 false
    (.leaf leaf_adv350Common_279_0)
    (.split 2 false
      (.split 0 true
        (.leaf leaf_adv350Common_279_1)
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350Common_279_2)
            (.split 1 true
              (.leaf leaf_adv350Common_279_3)
              (.leaf leaf_adv350Common_279_4)))
          (.leaf leaf_adv350Common_279_5)))
      (.split 0 true
        (.leaf leaf_adv350Common_279_6)
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv350Common_279_7)
            (.leaf leaf_adv350Common_279_8))
          (.leaf leaf_adv350Common_279_9))))

private theorem support_adv350Common_279 : ∀ j, ((model_adv350Common_279.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_279_0_valid : leaf_adv350Common_279_0.Valid model_adv350Common_279 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv350Common_279_0 (by decide +kernel)
private theorem leaf_adv350Common_279_1_valid : leaf_adv350Common_279_1.Valid model_adv350Common_279 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false) leaf_adv350Common_279_1 (by decide +kernel)
private theorem leaf_adv350Common_279_2_valid : leaf_adv350Common_279_2.Valid model_adv350Common_279 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_adv350Common_279_2 (by decide +kernel)
private theorem leaf_adv350Common_279_3_valid : leaf_adv350Common_279_3.Valid model_adv350Common_279 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_279_3 (by decide +kernel)
private theorem leaf_adv350Common_279_4_valid : leaf_adv350Common_279_4.Valid model_adv350Common_279 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_adv350Common_279_4 (by decide +kernel)
private theorem leaf_adv350Common_279_5_valid : leaf_adv350Common_279_5.Valid model_adv350Common_279 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv350Common_279_5 (by decide +kernel)
private theorem leaf_adv350Common_279_6_valid : leaf_adv350Common_279_6.Valid model_adv350Common_279 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv350Common_279_6 (by decide +kernel)
private theorem leaf_adv350Common_279_7_valid : leaf_adv350Common_279_7.Valid model_adv350Common_279 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_adv350Common_279_7 (by decide +kernel)
private theorem leaf_adv350Common_279_8_valid : leaf_adv350Common_279_8.Valid model_adv350Common_279 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_adv350Common_279_8 (by decide +kernel)
private theorem leaf_adv350Common_279_9_valid : leaf_adv350Common_279_9.Valid model_adv350Common_279 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_279) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_adv350Common_279_9 (by decide +kernel)

private theorem valid_adv350Common_279 : tree_adv350Common_279.Valid model_adv350Common_279 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_279_0_valid,⟨⟨leaf_adv350Common_279_1_valid,⟨⟨leaf_adv350Common_279_2_valid,⟨leaf_adv350Common_279_3_valid,leaf_adv350Common_279_4_valid⟩⟩,leaf_adv350Common_279_5_valid⟩⟩,⟨leaf_adv350Common_279_6_valid,⟨⟨leaf_adv350Common_279_7_valid,leaf_adv350Common_279_8_valid⟩,leaf_adv350Common_279_9_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_279 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_279.orders model_adv350Common_279.signs := by
    simpa only [model_adv350Common_279,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_279.orders model_adv350Common_279.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_279.orders model_adv350Common_279.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_279.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_274_0_valid
    · exact cap_adv350Common_274_1_valid
    · exact cap_adv350Common_274_2_valid
    · exact cap_adv350Common_274_3_valid
    · exact cap_adv350Common_274_4_valid
    · exact cap_adv350Common_274_6_valid
  have hExtra : model_adv350Common_279.extra.eval (chartPoint p X)≤model_adv350Common_279.extra.bound := by
    simp only [model_adv350Common_279,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_279.signs i (model_adv350Common_279.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_279 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_279,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_279 valid_adv350Common_279
private def cap_adv350Common_280_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_280_2_valid : cap_adv350Common_280_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_280_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_280 : ChartReplay 64 19 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 284578464763446924887985926403363804645425468640729379877402456331883226729243581834733565701964358381015959860024423042775954970682534506977021563686328935985164798163846577933831799726560642552673406293849741257246605111016504454392799699801756954321604641549955095427160149161582229344879372674012891812606274261994654479067616080005000644266289004524072596555253190552232462169039201048285256650392696576135724887086295034964806076819615355834580908675265833208181861912444362053822770337 j.val
  caps := ![cap_adv350Common_274_0,cap_adv350Common_274_6,cap_adv350Common_280_2,cap_adv350Common_274_1,cap_adv350Common_274_2]
  extra := asRow 0 0

private def leaf_adv350Common_280_0 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2609154430921840334053489042953444885025737743556798069422385130533670515701594303937032636228510855938046428994031889061599987994710920831183648477755108814366916477849235591460298891576464205262470011454357866180490852512225020709606235004731521 (-230891709743867839221/50000000000000000000:ℚ) true)
private def leaf_adv350Common_280_1 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2250893293764493080808862251902518648006132058848816954600952855033493727556774403211326012275642472069744568568401496837723147824861103300206595076336518857009989749736276898012789927233277433950738440418213292093961120079592458341448366644318465 (-2317194093771743400627/500000000000000000000:ℚ) true)
private def leaf_adv350Common_280_2 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2293366409853564350282637827257074461709654123025131056862783180472685622927289362306545650758633903495405338080401599703729560209043923095843371290509249243904467488705571936568272567076514746810945789764769541044000101991669779692103315013337221 (-286891652549026404879/62500000000000000000:ℚ) true)
private def leaf_adv350Common_280_3 : ReplayLeaf 19 5 := (decodeReplayLeaf 16 2446853605185113294075957657285488223958631078026049622581257134325820771429959516962826012483673891953456976880093826284129689727237430198624569773451014018291463392706216363718375253247040513989268501902377679151107183900958963844547482698490372 (-2316560195208767702643/500000000000000000000:ℚ) true)

private def tree_adv350Common_280 : ChartTree 19 5 :=
  .split 0 false
    (.leaf leaf_adv350Common_280_0)
    (.split 1 false
      (.leaf leaf_adv350Common_280_1)
      (.split 1 true
        (.leaf leaf_adv350Common_280_2)
        (.leaf leaf_adv350Common_280_3)))

private theorem support_adv350Common_280 : ∀ j, ((model_adv350Common_280.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_280_0_valid : leaf_adv350Common_280_0.Valid model_adv350Common_280 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_280) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_adv350Common_280_0 (by decide +kernel)
private theorem leaf_adv350Common_280_1_valid : leaf_adv350Common_280_1.Valid model_adv350Common_280 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_280) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_adv350Common_280_1 (by decide +kernel)
private theorem leaf_adv350Common_280_2_valid : leaf_adv350Common_280_2.Valid model_adv350Common_280 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_280) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_280_2 (by decide +kernel)
private theorem leaf_adv350Common_280_3_valid : leaf_adv350Common_280_3.Valid model_adv350Common_280 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_280) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_adv350Common_280_3 (by decide +kernel)

private theorem valid_adv350Common_280 : tree_adv350Common_280.Valid model_adv350Common_280 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_280_0_valid,⟨leaf_adv350Common_280_1_valid,⟨leaf_adv350Common_280_2_valid,leaf_adv350Common_280_3_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_280 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_280.orders model_adv350Common_280.signs := by
    simpa only [model_adv350Common_280,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_280.orders model_adv350Common_280.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_280.orders model_adv350Common_280.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_280.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_274_0_valid
    · exact cap_adv350Common_274_6_valid
    · exact cap_adv350Common_280_2_valid
    · exact cap_adv350Common_274_1_valid
    · exact cap_adv350Common_274_2_valid
  have hExtra : model_adv350Common_280.extra.eval (chartPoint p X)≤model_adv350Common_280.extra.bound := by
    simp only [model_adv350Common_280,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_280.signs i (model_adv350Common_280.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_280 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_280,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_280 valid_adv350Common_280
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 7 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 7 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_274 p ha hb X h
  · exact middlePrimal_replay_adv350Common_275 p ha hb X h
  · exact middlePrimal_replay_adv350Common_276 p ha hb X h
  · exact middlePrimal_replay_adv350Common_277 p ha hb X h
  · exact middlePrimal_replay_adv350Common_278 p ha hb X h
  · exact middlePrimal_replay_adv350Common_279 p ha hb X h
  · exact middlePrimal_replay_adv350Common_280 p ha hb X h

#print axioms solution
