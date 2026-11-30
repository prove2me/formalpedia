-- Prove2me | solution 1 for Hlawka320.b1r79
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:45:30.285514+00:00
-- url     : https://prove2.me/submissions/b6915e26-5b38-4f63-94c8-521126edaaea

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1Box0790_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_0_valid : cap_relativeHlawka320Band1Box0790_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_1_valid : cap_relativeHlawka320Band1Box0790_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_1) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_2_valid : cap_relativeHlawka320Band1Box0790_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_3_valid : cap_relativeHlawka320Band1Box0790_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_4_valid : cap_relativeHlawka320Band1Box0790_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_4) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_5_valid : cap_relativeHlawka320Band1Box0790_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_5) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_6_valid : cap_relativeHlawka320Band1Box0790_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_6) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1Box0790_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1Box0790_7_valid : cap_relativeHlawka320Band1Box0790_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1Box0790_7) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1Box0790 : ChartReplay 128 85 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative33d10n128 (by decide) (33/23:ℚ) 9514065857708998528592138620568427016092788577099213514733411553038881805811748822930250866395722310847405749923051370711022287005646142355809702386241545005438713655585894277923885233506342121745390422413696107542768276322416774122574082067054461829245385721132608326691301846988570580764425858947775654623107816288843896010487681941821308086935148376411243318559868462744387755209131246370641959367529696622091472582991637259486120030846124976719485689325959941542430245472638955921058548309146431649825812959487972737431490464122796782382660646755882163518208923097644796057710175821123269505282448621959561953060138205839909926065039477570111067876719872613076618102038528098332357944381509664117713123099220296245715976122690890981723856817872383612050120072942626679944321177031078613905215496645346697698447115521798388519958600914356345840440201407307468325272009068472560746558333386664488006334297805878038087426882149979326226642843573626174597488470938616724391784075902570560840824971402228834533566351594954414785447336723393654718671189951962449774792862752135214460121935952502452161765891994365684605984179576612065791144434513813559660403613110185190796795779257109781795981630964595082107788522288783303932988874500852566803916690150298630404181933615130658093561354034435025042562192607067890021370548188890464862011031967876471154105860364499502299298218711343662528024704491034972384631851321135350406782948775058727519155347245547790919491777071481797901543986515638172552510039452964360564796626159200903020524835489498904857039137876338746656928298775557051319538095095960655547276202286030152921197200499996548766570912783714074070366109779100101422400370935061088626993507055082052542370511951271633339022534783238514801390273292332218149728046033403641779663868856392357401687664840344752687650332584039209022438745097589276387142900873410229124276530636607423536421743416583385521413267148304939752559121900370074080881231340348944725031291542162923783390279892476221297811583234430070906294952619821811394952841094260942620908352995515160668661646967915512559828186729745140359520547556620537392224818789855164925252045651704156743129834650487733813659752896985137899322 j.val
  caps := ![cap_relativeHlawka320Band1Box0790_0,cap_relativeHlawka320Band1Box0790_1,cap_relativeHlawka320Band1Box0790_2,cap_relativeHlawka320Band1Box0790_3,cap_relativeHlawka320Band1Box0790_4,cap_relativeHlawka320Band1Box0790_5,cap_relativeHlawka320Band1Box0790_6,cap_relativeHlawka320Band1Box0790_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1Box0790_0 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3593825253470690612948683818433642864909163852073414244610684927158136624918058383163594741130979662745307469847231166654682903643160405280767927643179602250708112985378691521680939505008629148775210832884338738680292283490564454754318222449819777 (-1762285704437051816843187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_1 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3593824810672856832014351931353717948693222849875712856892071222724851453832026709154224801719673732064285914696700156008695691324340881796984033326026914236998741390192379640263794191715679852669817576932828739727914674867321879707669851964076161 (-88114273822190737586679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_2 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3592085683111650101984868408933834109412395559822612294077580628377395803332985284470056192521696894048432966216771712382028069431957219965372856486172374592941056363501236594371186180420779343234552556356877528250746093876796542784434761580724355 (-3522865339173458084123973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_3 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3592085136126090730934720827995901042331875067319629852825680003319441878584531792509281358398015952022345712971837317201037264367030626633808526948723946884079026732323849174621696283338918718313561962127208640967512833509022223864740164746043521 (-880716204466013339152893/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_4 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3580403999045460742413484961482187502228881298584766971158375121406503462372570355961290746588042865268115447918136826021593011881258416500488113304284388883252295868797284186988091222036250024520027077647656943725008575000482505301509961513832577 (-3511408790266274168589129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_5 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3594033733109443088775574769663344421196261742289155133431334546657320468093900962263432664125953952031216990923140819989339732221296250822697933001318378021112849391036042307972445065841821732510088970190232123785580526671663931401783704193216643 (-3524775845960283912939129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_6 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3594033316358541033629104321870621360194904334037849873136339657191367419711836497560519014603218661482561890500656103135299958610407276378779174525096551951697763418887434851935167294575259353391443209567941012659386780174263100381395607965044865 (-704955092026535326963983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_7 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3583401948753256076935562138669605472909723146557594380797471724490528272359481557773610850282580081408086782674879397926853837879258429824179383215038629747910871693166654727452987726914513504559683310551415122000454865712716394936773851443404929 (-3514348953806513934085071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_8 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3593830176340720649669190831294387644994904799354301407356645766171543416511539675293564106149186760700350520814042113941219336402092790604641726118480955191643972873170899054587214156261853233848703288845939541543807851272001725830571695712415872 (-88114405290583002975429/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_9 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3592089095259660766328069954660349558319269550127162529868738292343670046926083528857680144156322496470447941821879604820638992175296098999406435886391420675371864013154347762567010087324028733282280276136110843924261347016128197808720291035107456 (-1761434332242140971109607/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_10 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3593752921142252185935782318219862556816278483817381630055454789965870969378621514056566773541423573680332618135155329397706752969805251284935569487031743803303162205398772884859954711967761163506563110952627017834149413165136037728233444940148999 (-88112512049544393941679/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_11 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3584155278102582611625011261749106910152020988476452978178269646821917946294614155741154089144655763581458544659507546295228242353468499450967008303332922019326048002227323656661700848738268026197009127323314524580194514624327270211688736681062663 (-1757543909649292090365393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_12 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3593697597460004590327410550612340601833973363134723435455008025892271681472749308644998561257826367793855841763378058339604518972489558195703731989414335273463466328644466584402896732428434589063396871513146994449848190499171509563249084756357383 (-3524446226975063382023973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_13 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3588920251635091015634581154745085669167299139712543134722512084519532431255181023804517480087575408892113766691627176284445591399768046705421115972429073067671736139306691794438401799526062975766973888853510165452813142103043119767426579919761669 (-3519760910234350050685071/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_14 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3594034748939767099149934304221234727951168705429126809319927276971513522153059164573008905512262636054327306088502714752445075654636631846422465161326641040543174454089052173120082524169123295032179676934346897392780145610664893251111175614484608 (-440597105434378985240841/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_15 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3592661632858289870395426623242795940158281107938235672973014762692852564946225369378190973726779088106095640635762836473834905869325674616861367318778829398529505250622162884898885198458087074533024298342637938149506472374006708835046688054538503 (-880857556399045258665393/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_16 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3592602610511786869777934839063642887605482125245966420851081743330245670024360943914455324111650703175122498302684323560926289422209287463761439302667249781058268545272524462366259515043564495763352028634753066111040052051690393609684752133746951 (-3523372332549676073154759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_17 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3587110328514398278901814351027878598561686606970909432796814525370667035213810947794639758537049183554700278838268362771656937585932706150195091665706025295021186560427748793678104433801909261110833785689873897767785301040973032271060794354659591 (-1758992940349207067453757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1Box0790_18 : ReplayLeaf 85 8 := (decodeReplayLeaf 16 3590182147319582860575923744315141557238001694304608719917770767020434087504207034575011720464499515523026669991707003235203303299505664194860133327671954580135727587935551339749625055221610757552253898514145061112777324301878610759575149273116933 (-880249629583736898585471/212875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1Box0790 : ChartTree 85 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1Box0790_0)
            (.leaf leaf_relativeHlawka320Band1Box0790_1))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1Box0790_2)
            (.leaf leaf_relativeHlawka320Band1Box0790_3)))
        (.leaf leaf_relativeHlawka320Band1Box0790_4))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1Box0790_5)
          (.leaf leaf_relativeHlawka320Band1Box0790_6))
        (.leaf leaf_relativeHlawka320Band1Box0790_7)))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1Box0790_8)
            (.leaf leaf_relativeHlawka320Band1Box0790_9))
          (.split 1 true
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1Box0790_10)
              (.leaf leaf_relativeHlawka320Band1Box0790_11))
            (.leaf leaf_relativeHlawka320Band1Box0790_12)))
        (.leaf leaf_relativeHlawka320Band1Box0790_13))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band1Box0790_14)
          (.split 2 true
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band1Box0790_15)
              (.leaf leaf_relativeHlawka320Band1Box0790_16))
            (.leaf leaf_relativeHlawka320Band1Box0790_17)))
        (.leaf leaf_relativeHlawka320Band1Box0790_18)))

private def supportIndex_relativeHlawka320Band1Box0790 {n : ℕ} (start : ℕ) (h : start+n≤85)
    (j : Fin n) : Fin 85 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1Box0790_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1Box0790.support (supportIndex_relativeHlawka320Band1Box0790 0 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1Box0790_through85 : ∀ j : Fin 21, ((model_relativeHlawka320Band1Box0790.support (supportIndex_relativeHlawka320Band1Box0790 64 (by decide) j)).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1Box0790 : ∀ j, ((model_relativeHlawka320Band1Box0790.support j).witness).Valid supportGridRelative33d10n128 (33/23:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1Box0790 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1Box0790_through64 a
    rwa [hEq] at hValid
  by_cases ht85 : j.val<85
  · let a : Fin 21 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1Box0790 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1Box0790_through85 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1Box0790_0_valid : leaf_relativeHlawka320Band1Box0790_0.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka320Band1Box0790_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_1_valid : leaf_relativeHlawka320Band1Box0790_1.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1Box0790_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_2_valid : leaf_relativeHlawka320Band1Box0790_2.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band1Box0790_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_3_valid : leaf_relativeHlawka320Band1Box0790_3.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1Box0790_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_4_valid : leaf_relativeHlawka320Band1Box0790_4.Valid model_relativeHlawka320Band1Box0790 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1Box0790_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_5_valid : leaf_relativeHlawka320Band1Box0790_5.Valid model_relativeHlawka320Band1Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1Box0790_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_6_valid : leaf_relativeHlawka320Band1Box0790_6.Valid model_relativeHlawka320Band1Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1Box0790_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_7_valid : leaf_relativeHlawka320Band1Box0790_7.Valid model_relativeHlawka320Band1Box0790 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1Box0790_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_8_valid : leaf_relativeHlawka320Band1Box0790_8.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band1Box0790_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_9_valid : leaf_relativeHlawka320Band1Box0790_9.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1Box0790_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_10_valid : leaf_relativeHlawka320Band1Box0790_10.Valid model_relativeHlawka320Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320Band1Box0790_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_11_valid : leaf_relativeHlawka320Band1Box0790_11.Valid model_relativeHlawka320Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1Box0790_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_12_valid : leaf_relativeHlawka320Band1Box0790_12.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1Box0790_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_13_valid : leaf_relativeHlawka320Band1Box0790_13.Valid model_relativeHlawka320Band1Box0790 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1Box0790_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_14_valid : leaf_relativeHlawka320Band1Box0790_14.Valid model_relativeHlawka320Band1Box0790 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1Box0790_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_15_valid : leaf_relativeHlawka320Band1Box0790_15.Valid model_relativeHlawka320Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320Band1Box0790_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_16_valid : leaf_relativeHlawka320Band1Box0790_16.Valid model_relativeHlawka320Band1Box0790 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1Box0790_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_17_valid : leaf_relativeHlawka320Band1Box0790_17.Valid model_relativeHlawka320Band1Box0790 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1Box0790_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1Box0790_18_valid : leaf_relativeHlawka320Band1Box0790_18.Valid model_relativeHlawka320Band1Box0790 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1Box0790) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1Box0790_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1Box0790 : tree_relativeHlawka320Band1Box0790.Valid model_relativeHlawka320Band1Box0790 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1Box0790_0_valid,leaf_relativeHlawka320Band1Box0790_1_valid⟩,⟨leaf_relativeHlawka320Band1Box0790_2_valid,leaf_relativeHlawka320Band1Box0790_3_valid⟩⟩,leaf_relativeHlawka320Band1Box0790_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1Box0790_5_valid,leaf_relativeHlawka320Band1Box0790_6_valid⟩,leaf_relativeHlawka320Band1Box0790_7_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1Box0790_8_valid,leaf_relativeHlawka320Band1Box0790_9_valid⟩,⟨⟨leaf_relativeHlawka320Band1Box0790_10_valid,leaf_relativeHlawka320Band1Box0790_11_valid⟩,leaf_relativeHlawka320Band1Box0790_12_valid⟩⟩,leaf_relativeHlawka320Band1Box0790_13_valid⟩,⟨⟨leaf_relativeHlawka320Band1Box0790_14_valid,⟨⟨leaf_relativeHlawka320Band1Box0790_15_valid,leaf_relativeHlawka320Band1Box0790_16_valid⟩,leaf_relativeHlawka320Band1Box0790_17_valid⟩⟩,leaf_relativeHlawka320Band1Box0790_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1Box0790 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1Box0790.orders model_relativeHlawka320Band1Box0790.signs := by
    simpa only [model_relativeHlawka320Band1Box0790,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1Box0790.orders model_relativeHlawka320Band1Box0790.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1Box0790.orders model_relativeHlawka320Band1Box0790.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1Box0790.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1Box0790_0_valid
    · exact cap_relativeHlawka320Band1Box0790_1_valid
    · exact cap_relativeHlawka320Band1Box0790_2_valid
    · exact cap_relativeHlawka320Band1Box0790_3_valid
    · exact cap_relativeHlawka320Band1Box0790_4_valid
    · exact cap_relativeHlawka320Band1Box0790_5_valid
    · exact cap_relativeHlawka320Band1Box0790_6_valid
    · exact cap_relativeHlawka320Band1Box0790_7_valid
  have hExtra : model_relativeHlawka320Band1Box0790.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1Box0790.extra.bound := by
    simp only [model_relativeHlawka320Band1Box0790,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1Box0790.signs i (model_relativeHlawka320Band1Box0790.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1Box0790 p (131/40 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridRelative33d10n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative33d10n128,support_relativeHlawka320Band1Box0790,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1Box0790 valid_relativeHlawka320Band1Box0790
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(33/10 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1Box0790 p ha hb X h he ht

#print axioms solution
