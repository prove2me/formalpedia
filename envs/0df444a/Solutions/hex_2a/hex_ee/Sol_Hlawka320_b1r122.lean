-- Prove2me | solution 1 for Hlawka320.b1r122
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T18:05:13.833323+00:00
-- url     : https://prove2.me/submissions/c8eb5b58-b675-4641-a2cb-b63dadc76e50

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative33d10n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridRelative33d10n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative33d10n128[i.val]!⟩

theorem supportGridValidRelative33d10n128 : supportGridRelative33d10n128.Valid (33/23:ℚ) (33/23:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (527/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (585562265613/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (808411478427/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3085562265613/2500000000000 : ℝ) ^ (527/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3085562265613/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(527/160:ℚ)) ⟨3085562265613, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6979536009653/5000000000000 : ℝ) ^ (527/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6979536009653/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(527/160:ℚ)) ⟨6979536009653, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (527/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(819736249/685100000:ℚ),(764551833/342550000:ℚ),(71317/100000:ℚ),(585562265613/2500000000000:ℚ),(808411478427/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1Box1220_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000523/2500000000000:ℚ),(128723/50000000:ℚ),(128723/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_0_valid : cap_relativeHlawka320Band1Box1220_0.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_0) (p:=(527/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(662715873/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994995963757/2000000000000:ℚ),(2259061/100000000:ℚ),(32157/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_1_valid : cap_relativeHlawka320Band1Box1220_1.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_1) (p:=(527/160:ℚ)) (caps:=![⟨(662715873/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(662715873/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000523/2500000000000:ℚ),(629127/50000000:ℚ),(128723/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_2_valid : cap_relativeHlawka320Band1Box1220_2.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_2) (p:=(527/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(662715873/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994995963757/2000000000000:ℚ),(32157/12500000:ℚ),(2259061/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_3_valid : cap_relativeHlawka320Band1Box1220_3.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_3) (p:=(527/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(20796722613/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1989999736257/2000000000000:ℚ),(564351/25000000:ℚ),(564351/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_4_valid : cap_relativeHlawka320Band1Box1220_4.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_4) (p:=(527/160:ℚ)) (caps:=![⟨(662715873/625000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(20796722613/2000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(997497981707/1000000000000:ℚ),(125733/10000000:ℚ),(2259061/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_5_valid : cap_relativeHlawka320Band1Box1220_5.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_5) (p:=(527/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(662715873/625000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(629127/50000000:ℚ),(629127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_6_valid : cap_relativeHlawka320Band1Box1220_6.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_6) (p:=(527/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000523/2500000000000:ℚ),(128723/50000000:ℚ),(629127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_7_valid : cap_relativeHlawka320Band1Box1220_7.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_7) (p:=(527/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(20796722613/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box1220_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(997497981707/1000000000000:ℚ),(2259061/100000000:ℚ),(125733/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box1220_8_valid : cap_relativeHlawka320Band1Box1220_8.Valid (527/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box1220_8) (p:=(527/160:ℚ)) (caps:=![⟨(662715873/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(662715873/625000000000:ℚ),(20796722613/2000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20796722613/2000000000000:ℚ),(20796722613/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1Box1220 : ChartReplay 128 128 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 30532996264979512426764329614078305149431661559184333787282349892562396964369514536798380774896758040063406083595727593165705457323239325402013272727672301293932856173066431756690588596271787780212693130003863918635096660615777317395341081296236922644199087112079242479096517486279777307771378289397776734749417254770741361673733531055187227677320578262719922191641888655761031894917765952130110071393069775101160513366513924658239604117321683517323617086585062343799808227826631508883116915793923210501127275168364859190042621876253633356686467620049754449286688534527852274898092111971523179451774231876560443134181669723012495743262142002166822980304650312325455932987193610228679291566511954368175978526750923514932597795490616946278075500980363662311332641419470248782480900178308636757238389425053443590991234086854593538155689381235589643747083326719760262556733015977670602562553690661607611578995976790112025682886305714516443380208327060789404608847647056557160717879088334954047584128645388249535604660206790451486179388520424347007053247305736103242789845288749820026327992763785728272388270832597342742523731546832571391177761541962764319900555577910607490975658669703973581343038031750598750313121160569634102688018560403529942160580934863978590387463152809651045889729204680845645283693333468808560221734630641931666859563305747629795092813824332127349113572606220607833604000637786492860690177951634755291407994650312556111160323572229666738860104029171329347476754324873479078931375671228013893878568572379120868796717158023926892692494759629416543436825000219751293731585069928320775576534846727275593093506772307870323582574131895188674800654776027339053897147213697869143798410501722839503774637747765878552045054460076947783989733819241951427638802574228471323878509770117990314120853204268057676099451187061529459874679994844259875622529876394096682778278317564842183160128409182702425755499704932715446527385389736578563452063210527998703902855304803154260762518272438816328980956442859655145276658418368338527705803054502733677006635664548305212882890408814459940872342209167011633447750938726878381683341719723691415752851471607247480167396387270860892951306963870473404121540248947164100817079886456421765735641197225868500155007690824220809696289843244832265940005030254829569213750615672320512396733829399184270151799297823674111073819792713921329555649157389808457355851135002813674110724044936925038001328654518880885705443272260451396085713318377901575380882655210976729085465908599519380862315428655448604510765296723857125596468250121591858944525203799126290875826694886026059897737906647928657086139426921153697247270989656506151950557363859680931996905520493420018308105560407903435981717044874435439904152553393821197656051459280305964564133996192766774082438524456764570044506628859259171148155887977219921520928826030721400973569418819583771581991567948845020911838034685660920402527736922854884399799329684420178773621362044988582115732352322576446714245634932896081412800294142076693132590995052700957071985586566719311103665836259801466763025418253905909058036195363125414190539985580510939432328158942650884885430127902040463296193078391840792400030641551869046512629622489332149205810884480056817115440258068872675417876539110611296987893170070223865510745893222881265776 j.val
  caps := ![cap_relativeHlawka320Band1Box1220_0,cap_relativeHlawka320Band1Box1220_1,cap_relativeHlawka320Band1Box1220_2,cap_relativeHlawka320Band1Box1220_3,cap_relativeHlawka320Band1Box1220_4,cap_relativeHlawka320Band1Box1220_5,cap_relativeHlawka320Band1Box1220_6,cap_relativeHlawka320Band1Box1220_7,cap_relativeHlawka320Band1Box1220_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1Box1220_0 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626868520852032065633458735234898825392331034128850797358720384445593291241529042858314518151275887634744421945825427181855029542031483347548965405807796800520974715694752371486793725426897821769984281039478927900971890444647971208649330872131840 (-1788671127958876803958851/428187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_1 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626833409588533830444025764025642221651439836141837234489544271261772619709381473256403662451220118615183947429807644493408944958337959050085738040087379842117571081391507926612807062804994241529603334838486571752549716640391820651798122036306176 (-1430923026191260995072991/342550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_2 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626515428650266598348932718056716763407105583808969499395141052166624108201862981879651743872076123854679721636514327326222968623244361677767732349434418923623664417177161580783869716390816848425324643876668214062012352950042270714961515814961280 (-286159521256641821979/68510000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_3 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626515063993227251452315891392734502179789417694759200073403899114872610747374695915489771282489615834532707440101567920494687729959045796052668994715571840512847652620121136701887864050881718856577654927789714034111448277038485859364588705472640 (-7153987269651577696470449/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_4 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626685176502059483652609436822598049537670427686041201482020231704349336144728628051011644938354680100291404617903966672424927797259445177293983711616384949431323153660231690191884740391624825842507938853803005750351523630972265702413857807245568 (-894290339101644353133851/214093750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_5 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626684681610362946403809737139074693719083061457439748902566355136604513437900066923454284729414176214263921964595626839319910695782418159989651833269501804213420821112201898320689624443990279677978750994394043426983745331581201667963223878246656 (-1430864365646155687927991/342550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_6 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3628435035398994535689838994468986854196581466360756298648666960224147811687110737086615717438769817100802628496683343413603587904530957361847891053027910536989709689832537673401874876668766871781806942111413291517037650570177967796187753444385025 (-7157774702244117484545449/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_7 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626834243090338075381423662982914176101157916840051037959816335488883588990644188688414646372034453257729851006509016165347176762696736201099295527169110837642970187230599011431350486737237661269487717221270342603699867600613586107054658507612416 (-1788654256015981487809899/428187500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_8 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626515819354236530614799013816997728422366982785643878704506050253282872163315013674489011762465510741487281001775138148995919330403270238358460179925016264881127813281424269634405404574264071010116589727375580501846223551596215992794676240687232 (-7153988785818488234904551/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_9 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3628439854081298856616445021680239792082362395308185444603061533517512619043817347988878483889178302942247063106372686763436067277831164144236056209927137492597026349546862523746869742775075125794088760700824769415045839516780333650058585825976578 (-7157784305804090465220449/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_10 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3627177255129661095540971547518743394670156432128654037294846070475581701464051450880214043457869798415116043589330629076484633221509756596854509273892880266447783814665728243569630810975393253845094966366131843991738389089650878286825779033383168 (-7155293444227362996592051/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_11 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626990238162363679167216660970602248417836258419590313936864054836262297612213356221765049392603464127290413926737796703044833287307731359990806319404797279768442490998068440984501503760403178460717813141172029112612207318395371324375899361353985 (-1430984936122407877084509/342550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_12 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3627223905183759665596229149578382436546806120143356477240194578176729898365645252540919391186483379404017724928315407501412476095845082669934260828839858682318548602410265673132393148860396712223435883793949009018896635461789481042652714909933824 (-715538550554859602148259/171275000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_13 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3627101797169457918275564712905262255254514007435732189397286531361775633125569248236275078764130909331448749523982903816774832107866299511395609225031176429912499457164151847395391132942281139776616702037697367311038219158685328582258131836182785 (-1431028957147927611571473/342550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_14 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3624666330944779898606293715388422467032454638558970395260512365809638113010390614726467546397221791558074712533601929276913132158510320556706219362028536365623825130167659002037227761568314488500560191121601288531860653468119572474571984087945346 (-7150340174260399008250223/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_15 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3628357728106662955075966675598354319182939332791788754432124309518926408085839230922603855080668548509161227619846265428569992869007339471066184177776850269289324153057900416609788570509879431538125050710393895093786136494016202598802964660199686 (-7157622206549316556937553/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_16 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3626128657766227548040168595241089389233450892888139457008546935994770508745667183984781023034057423487956146528540288934731550126178973944747388639702648716236788588514244818613587388936019523334106030329665554734298965938260546127485693384827138 (-7153225039386308471875359/1712750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_17 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3627026052693009127135991917478116016677160165606698561254688221606268979401278661910046268128614094033794026322094857253889044527784420387390760722605601975688657391368648792391617924405667683438416312244181543615211875381635765580974700020736258 (-1430999036992008988819509/342550000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box1220_18 : ReplayLeaf 128 9 := (decodeReplayLeaf 16 3623913262064766465211890415943458553304373548026170973521756810339831548998700550688462342149492214599523907386520355825384258000196684373288004525808453555594751778079614506613701538748891562828061853427716729977188128457259893306092754604163202 (-357442734894479255492409/85637500000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1Box1220 : ChartTree 128 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1Box1220_0)
              (.leaf leaf_relativeHlawka320Band1Box1220_1))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1Box1220_2)
              (.leaf leaf_relativeHlawka320Band1Box1220_3)))
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1Box1220_4)
              (.leaf leaf_relativeHlawka320Band1Box1220_5))
            (.leaf leaf_relativeHlawka320Band1Box1220_6)))
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1Box1220_7)
              (.leaf leaf_relativeHlawka320Band1Box1220_8))
            (.leaf leaf_relativeHlawka320Band1Box1220_9))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1Box1220_10)
              (.leaf leaf_relativeHlawka320Band1Box1220_11))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1Box1220_12)
              (.leaf leaf_relativeHlawka320Band1Box1220_13)))))
      (.leaf leaf_relativeHlawka320Band1Box1220_14))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1Box1220_15)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1Box1220_16)
          (.leaf leaf_relativeHlawka320Band1Box1220_17))
        (.leaf leaf_relativeHlawka320Band1Box1220_18)))

private def supportIndex_relativeHlawka320Band1Box1220 {n : ℕ} (start : ℕ) (h : start+n≤128)
    (j : Fin n) : Fin 128 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1Box1220_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1Box1220.support (supportIndex_relativeHlawka320Band1Box1220 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1Box1220_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1Box1220.support (supportIndex_relativeHlawka320Band1Box1220 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1Box1220 : ∀ j, ((model_relativeHlawka320Band1Box1220.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1Box1220 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1Box1220_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1Box1220 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1Box1220_through128 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1Box1220_0_valid : leaf_relativeHlawka320Band1Box1220_0.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1Box1220_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_1_valid : leaf_relativeHlawka320Band1Box1220_1.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1Box1220_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_2_valid : leaf_relativeHlawka320Band1Box1220_2.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1Box1220_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_3_valid : leaf_relativeHlawka320Band1Box1220_3.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band1Box1220_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_4_valid : leaf_relativeHlawka320Band1Box1220_4.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1Box1220_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_5_valid : leaf_relativeHlawka320Band1Box1220_5.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1Box1220_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_6_valid : leaf_relativeHlawka320Band1Box1220_6.Valid model_relativeHlawka320Band1Box1220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1Box1220_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_7_valid : leaf_relativeHlawka320Band1Box1220_7.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1Box1220_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_8_valid : leaf_relativeHlawka320Band1Box1220_8.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1Box1220_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_9_valid : leaf_relativeHlawka320Band1Box1220_9.Valid model_relativeHlawka320Band1Box1220 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1Box1220_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_10_valid : leaf_relativeHlawka320Band1Box1220_10.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1Box1220_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_11_valid : leaf_relativeHlawka320Band1Box1220_11.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1Box1220_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_12_valid : leaf_relativeHlawka320Band1Box1220_12.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1Box1220_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_13_valid : leaf_relativeHlawka320Band1Box1220_13.Valid model_relativeHlawka320Band1Box1220 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1Box1220_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_14_valid : leaf_relativeHlawka320Band1Box1220_14.Valid model_relativeHlawka320Band1Box1220 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1Box1220_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_15_valid : leaf_relativeHlawka320Band1Box1220_15.Valid model_relativeHlawka320Band1Box1220 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1Box1220_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_16_valid : leaf_relativeHlawka320Band1Box1220_16.Valid model_relativeHlawka320Band1Box1220 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box1220_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_17_valid : leaf_relativeHlawka320Band1Box1220_17.Valid model_relativeHlawka320Band1Box1220 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box1220_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box1220_18_valid : leaf_relativeHlawka320Band1Box1220_18.Valid model_relativeHlawka320Band1Box1220 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box1220) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1Box1220_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1Box1220 : tree_relativeHlawka320Band1Box1220.Valid model_relativeHlawka320Band1Box1220 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1Box1220_0_valid,leaf_relativeHlawka320Band1Box1220_1_valid⟩,⟨leaf_relativeHlawka320Band1Box1220_2_valid,leaf_relativeHlawka320Band1Box1220_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1Box1220_4_valid,leaf_relativeHlawka320Band1Box1220_5_valid⟩,leaf_relativeHlawka320Band1Box1220_6_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1Box1220_7_valid,leaf_relativeHlawka320Band1Box1220_8_valid⟩,leaf_relativeHlawka320Band1Box1220_9_valid⟩,⟨⟨leaf_relativeHlawka320Band1Box1220_10_valid,leaf_relativeHlawka320Band1Box1220_11_valid⟩,⟨leaf_relativeHlawka320Band1Box1220_12_valid,leaf_relativeHlawka320Band1Box1220_13_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1Box1220_14_valid⟩,⟨leaf_relativeHlawka320Band1Box1220_15_valid,⟨⟨leaf_relativeHlawka320Band1Box1220_16_valid,leaf_relativeHlawka320Band1Box1220_17_valid⟩,leaf_relativeHlawka320Band1Box1220_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1Box1220 (p : ℝ) (hpa : (527/160 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1Box1220.orders model_relativeHlawka320Band1Box1220.signs := by
    simpa only [model_relativeHlawka320Band1Box1220,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1Box1220.orders model_relativeHlawka320Band1Box1220.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1Box1220.orders model_relativeHlawka320Band1Box1220.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1Box1220.caps j).Valid (527/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1Box1220_0_valid
    · exact cap_relativeHlawka320Band1Box1220_1_valid
    · exact cap_relativeHlawka320Band1Box1220_2_valid
    · exact cap_relativeHlawka320Band1Box1220_3_valid
    · exact cap_relativeHlawka320Band1Box1220_4_valid
    · exact cap_relativeHlawka320Band1Box1220_5_valid
    · exact cap_relativeHlawka320Band1Box1220_6_valid
    · exact cap_relativeHlawka320Band1Box1220_7_valid
    · exact cap_relativeHlawka320Band1Box1220_8_valid
  have hExtra : model_relativeHlawka320Band1Box1220.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1Box1220.extra.bound := by
    simp only [model_relativeHlawka320Band1Box1220,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1Box1220.signs i (model_relativeHlawka320Band1Box1220.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1Box1220 p (527/160 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1Box1220,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1Box1220 valid_relativeHlawka320Band1Box1220
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (527/160 : ℝ)≤p) (hb : p≤(33/10 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (819736249/685100000 : ℝ) (764551833/342550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1Box1220 p ha hb X h he ht

#print axioms solution
