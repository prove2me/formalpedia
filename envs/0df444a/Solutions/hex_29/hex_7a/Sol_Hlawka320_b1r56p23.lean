-- Prove2me | solution 1 for Hlawka320.b1r56p23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:51:55.003436+00:00
-- url     : https://prove2.me/submissions/394410a0-cad2-4fc4-8733-ddc38f0d09f0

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

def gridExponentsRelative2087d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112873645637, 10112873645640), (10226134961468, 10226134961471), (10339782281505, 10339782281508),
  (10453813959606, 10453813959609), (10568228369084, 10568228369087), (10683023902342, 10683023902345), (10798198970497, 10798198970500),
  (10913752003034, 10913752003037), (11029681447454, 11029681447457), (11145985768938, 11145985768941), (11262663450023, 11262663450026),
  (11379712990277, 11379712990280), (11497132905990, 11497132905993), (11614921729869, 11614921729872), (11733078010743, 11733078010746),
  (11851600313273, 11851600313276), (11970487217671, 11970487217674), (12089737319425, 12089737319428), (12209349229033, 12209349229036),
  (12329321571737, 12329321571740), (12449652987271, 12449652987274), (12570342129613, 12570342129616), (12691387666738, 12691387666741),
  (12812788280383, 12812788280386), (12934542665816, 12934542665819), (13056649531606, 13056649531609), (13179107599405, 13179107599408),
  (13301915603730, 13301915603733), (13425072291755, 13425072291758), (13548576423098, 13548576423101), (13672426769625, 13672426769628),
  (13796622115253, 13796622115256), (13921161255751, 13921161255754), (14046042998558, 14046042998561), (14171266162596, 14171266162599),
  (14296829578089, 14296829578092), (14422732086385, 14422732086388), (14548972539790, 14548972539793), (14675549801389, 14675549801392),
  (14802462744889, 14802462744892), (14929710254455, 14929710254458), (15057291224547, 15057291224550), (15185204559771, 15185204559774),
  (15313449174723, 15313449174726), (15442023993844, 15442023993847), (15570927951270, 15570927951273), (15700159990692, 15700159990695),
  (15829719065214, 15829719065217), (15959604137219, 15959604137222), (16089814178234, 16089814178237), (16220348168796, 16220348168799),
  (16351205098326, 16351205098329), (16482383964999, 16482383965002), (16613883775626, 16613883775629), (16745703545526, 16745703545529),
  (16877842298412, 16877842298415), (17010299066271, 17010299066274), (17143072889250, 17143072889253), (17276162815547, 17276162815550),
  (17409567901294, 17409567901297), (17543287210456, 17543287210459), (17677319814721, 17677319814724), (17811664793396, 17811664793399),
  (17946321233306, 17946321233309), (18081288228694, 18081288228697), (18216564881120, 18216564881123), (18352150299368, 18352150299371),
  (18488043599349, 18488043599352), (18624243904008, 18624243904011), (18760750343233, 18760750343236), (18897562053765, 18897562053768),
  (19034678179111, 19034678179114), (19172097869454, 19172097869457), (19309820281573, 19309820281576), (19447844578754, 19447844578757),
  (19586169930712, 19586169930715), (19724795513509, 19724795513512), (19863720509474, 19863720509477), (20002944107125, 20002944107128),
  (20142465501096, 20142465501099), (20282283892056, 20282283892059), (20422398486638, 20422398486641), (20562808497367, 20562808497370),
  (20703513142589, 20703513142592), (20844511646397, 20844511646400), (20985803238566, 20985803238569), (21127387154482, 21127387154485),
  (21269262635077, 21269262635080), (21411428926764, 21411428926767), (21553885281370, 21553885281373), (21696630956072, 21696630956075),
  (21839665213340, 21839665213343), (21982987320866, 21982987320869), (22126596551515, 22126596551518), (22270492183253, 22270492183256),
  (22414673499100, 22414673499103), (22559139787063, 22559139787066), (22703890340085, 22703890340088), (22848924455987, 22848924455990),
  (22994241437413, 22994241437416), (23139840591776, 23139840591779), (23285721231205, 23285721231208), (23431882672492, 23431882672495),
  (23578324237041, 23578324237044), (23725045250815, 23725045250818), (23872045044291, 23872045044294), (24019322952402, 24019322952405),
  (24166878314499, 24166878314502), (24314710474294, 24314710474297), (24462818779819, 24462818779822), (24611202583375, 24611202583378),
  (24759861241490, 24759861241493), (24908794114871, 24908794114874), (25058000568362, 25058000568365), (25207479970899, 25207479970902),
  (25357231695467, 25357231695470), (25507255119057, 25507255119060), (25657549622625, 25657549622628), (25808114591050, 25808114591053),
  (25958949413095, 25958949413098), (26110053481365, 26110053481368), (26261426192268, 26261426192271), (26413066945976, 26413066945979),
  (26564975146387, 26564975146390), (26717150201088, 26717150201091), (26869591521315, 26869591521318), (27022298521919, 27022298521922),
  (27175270621329, 27175270621332)
]

def supportGridRelative2087d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2087d640n128[i.val]!⟩

theorem supportGridValidRelative2087d640n128 : supportGridRelative2087d640n128.Valid (2087/1447:ℚ) (2087/1447:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1043/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (296209043971/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (819295174179/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1546209043971/1250000000000 : ℝ) ^ (1043/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1546209043971/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(1043/320:ℚ)) ⟨1546209043971, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (7004131350063/5000000000000 : ℝ) ^ (1043/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7004131350063/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1043/320:ℚ)) ⟨7004131350063, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1043/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1605864341/1355900000:ℚ),(1531054197/677950000:ℚ),(71317/100000:ℚ),(296209043971/1250000000000:ℚ),(819295174179/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560230_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34929/12500000:ℚ),(34929/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_0_valid : cap_relativeHlawka320Band1BoxCap560230_0.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_0) (p:=(1043/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(711821483/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000583/2500000000000:ℚ),(58383/100000000:ℚ),(34929/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_1_valid : cap_relativeHlawka320Band1BoxCap560230_1.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_1) (p:=(1043/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(74336387/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74336387/625000000000:ℚ),(711821483/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(79977895217/80000000000:ℚ),(391/78125:ℚ),(17463/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_2_valid : cap_relativeHlawka320Band1BoxCap560230_2.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_2) (p:=(1043/320:ℚ)) (caps:=![⟨(74336387/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74336387/625000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(711821483/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998618448041/5000000000000:ℚ),(391/78125:ℚ),(58379/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_3_valid : cap_relativeHlawka320Band1BoxCap560230_3.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_3) (p:=(1043/320:ℚ)) (caps:=![⟨(74336387/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(74336387/625000000000:ℚ),(74336387/625000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(74336387/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(79955794317/80000000000:ℚ),(250219/50000000:ℚ),(250219/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_4_valid : cap_relativeHlawka320Band1BoxCap560230_4.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_4) (p:=(1043/320:ℚ)) (caps:=![⟨(74336387/625000000000:ℚ),(74336387/625000000000:ℚ)⟩,⟨(74336387/625000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(74336387/625000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(711821483/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4986825729643/5000000000000:ℚ),(279211/100000000:ℚ),(477463/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_5_valid : cap_relativeHlawka320Band1BoxCap560230_5.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_5) (p:=(1043/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5452940013/500000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(5452940013/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4986825729643/5000000000000:ℚ),(477463/20000000:ℚ),(279211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_6_valid : cap_relativeHlawka320Band1BoxCap560230_6.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_6) (p:=(1043/320:ℚ)) (caps:=![⟨(711821483/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(711821483/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005557/10000000000000:ℚ),(1333373/100000000:ℚ),(34929/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_7_valid : cap_relativeHlawka320Band1BoxCap560230_7.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_7) (p:=(1043/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(711821483/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9973651462229/10000000000000:ℚ),(477463/20000000:ℚ),(1332327/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_8_valid : cap_relativeHlawka320Band1BoxCap560230_8.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_8) (p:=(1043/320:ℚ)) (caps:=![⟨(711821483/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(711821483/625000000000:ℚ),(5452940013/500000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(5452940013/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973651462229/10000000000000:ℚ),(1332327/100000000:ℚ),(477463/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_9_valid : cap_relativeHlawka320Band1BoxCap560230_9.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_9) (p:=(1043/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5452940013/500000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(711821483/625000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(5452940013/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560230_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005557/10000000000000:ℚ),(1333373/100000000:ℚ),(1333373/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560230_10_valid : cap_relativeHlawka320Band1BoxCap560230_10.Valid (1043/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560230_10) (p:=(1043/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5452940013/500000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5452940013/500000000000:ℚ),(5452940013/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560230 : ChartReplay 128 134 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2087d640n128 (by decide) (2087/1447:ℚ) 6433813232155505681541023126545074015092994711968757391120681577424057367760947306845227516790754614920711441435719245415660846284149161382632148956155840050859094013120948184715862904606557758852393323232660086558440586212032277884013150571949075640210838400139512075039160261831552327255792161748710654602558771359697218007172777556155084154983744089358259957762098589532532825208146240245139823031888006964981893394037746399034635127739718326541673942364835091324543692603273860807393957831019223907497328804504989804223344145677854617560057143356305360204272411878960846990282151127591640122484923932950893621566325129197720904762494052558612314662305453700495331594058807703875476031821615506510758035994518066252900469500966737250804874317744784688734813961685906312480284553539367281932081719032967497324764756534916323622999070277810837885376859541740837182778203571833823478652863002679700335422908230875910668852441170245996177191085749799560564217878893924985836705842944422871544234088834308799172897476312698526875089806995395645231395962383947683064653265090617308934950051398145433003707752076651967070746434022527515844724765929508550306215270263700895986511634585904693622013511299203457616287803662162933901907629615121770442667506726616955535991610287892900252160309487000163416651199251749261752216698654403960297876027549870750848436143797907048054082638442679875188672215931343415503284948637562683395531749795065427172632128728675662721710980448771775206416702398616443166103179014660252285039366317908726105654008573780862520710589859512556408970774584362969208374570292415239899893078367350647880200105117024000878145469226550205688157671187010559165010199976698046359619800546948721327347925313639465202140202748221945231051751656517738947939468394960379808626413992949210774767686661010495786651891022646533387692299250456533949520771823689942240915173621054037273077800960017716534935074346989174361206910401393541652789751129843113152734972758935931817688418107560837449260516919355655067141986167033304918840242985665503417043722671312773126183197302230217810452512888686675279914919184753253282575368409785924157739935092086558281603716596487483533872805980334763525212493444754722310509744078625272851912943478546128654473644984464202136390713891568754481948271250656563555549464124703465682465756258001688777842987154994679141205325026758330922990949979171000832692481329253962816929977708586243607124280483442666369878803554553576632994650765047877308847288432955462624201089080770694120176564886989541873093490477106875960670876764412270428536856553523582947649545542966299390415939573925108957749295394815742959993728983632137540171171787188177863584800678120282153763873707367787282121011515636720862306966858228973554247518090102763393751844085404250930089641124817202232920293567576971693371203680518312646158543472239827163394741475132169229468023319425853030911471655840361517456073657544869254496577772962815782324720954113861745419427163935781026958562918175683983601932601125507204539004928184786816708839730863538733796196685745715043879620743841722718493722021244579308894177984771251991759939329381074237753055363478976854082958990590297206347432286009800242787444278322060631596438706192016147304121273242226391804803704583042373063022328592871848990133312869372009334389327727116010965606559133697001331203534897715472770781115544004373700047674437107299751166436858784415634559275417383493644199076976504537985216336034 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560230_0,cap_relativeHlawka320Band1BoxCap560230_1,cap_relativeHlawka320Band1BoxCap560230_2,cap_relativeHlawka320Band1BoxCap560230_3,cap_relativeHlawka320Band1BoxCap560230_4,cap_relativeHlawka320Band1BoxCap560230_5,cap_relativeHlawka320Band1BoxCap560230_6,cap_relativeHlawka320Band1BoxCap560230_7,cap_relativeHlawka320Band1BoxCap560230_8,cap_relativeHlawka320Band1BoxCap560230_9,cap_relativeHlawka320Band1BoxCap560230_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560230_0 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564974031319256582544471256991393524351328565549470269541752548605229512948086807128349332564799963461864343299329509071903594421513610081873048818399040485817300387668416164244769806667846311994049787057278664428248103801692341445372685789872384 (-6959190859182969244853949/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_1 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564670506427904117194168734860582441218011696692433511272822144967418607753971502785749261500295523553824663334788329095868583625593790958849241216123307733445607220895237372388095206364371840543051344125273929202772772889903859588715828492550400 (-55668787764229482409557/13559000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_2 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564930376662266142424964565690859843434968794379643448623093367671893073170607374107696964071215711165696986767127836855374330960835883614633197706225292344629131525505689104966499827741957841135553656369683958121278957021410098656821499926683777 (-1739776401486241854841293/423718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_3 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564981272366179729635686648300280754782300316564039225839953867743683071607706494834350153392572151834252731013682069888723510507871363172833856601642033174365744309956888626148162832049404388812648266006994062300612764058730500914530538293915779 (-6959204886339121693933953/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_4 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564944103395102873083565013963842397989664774432469454394430670883366944177183540316829378391830672078788819990546440358338828159747159392728761584974202016569142177280835707773205283915888968331700528270707151773334078800605525006387596605964548 (-1739783110571446179462957/423718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_5 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564950302564770652590422327024061354389991893309964076720666221575022719208122341586316528270909304436068807998384000524462402161666920865697174250255536581039260499874735356592869941591562171083182105317625753835797108437658786150824914123145476 (-27836578085612005057707/6779500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_6 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3561919403488781928469805225469853301111675486306344299104916119905417218475481530169287963870017986465074927519930059982937106911860977755779901352213075842321872475094516107418534232265888823552124551058008902998537351614970392729389638271197314 (-1738306940415117972438909/423718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_7 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564767479153425848696524100487140936611619616347709501080145368541316003873469899145224991572053318009144872176980736167851103637190853752280069124784007409443756347000619732605634813957263434777666775898610405700132403055003905203974408324956416 (-3479393776301257408005879/847437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_8 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3560943789627071273089494981835377595861795973201812116908780271943192533832716838902518857659949535197951100138432304060223266538355891051729761190211019680652254665800619680975761681675808595573162793430506664973220406148942319195749656128000130 (-6951323412517200767556621/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_9 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564874792510704552151477398634400077363213759948719267029511349107370541113889695201255537165482706849141192784196667113513454931980635083000096719678421453918083160081572404827187963444791465956750046205170050636464779629119258942413033655156992 (-6958997283034400260193379/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_10 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564680065651719861452399944908785567764075080327710339762471513724152861011681483630312869303369850714159062203183681755810144355321596661758220517185304873646669126988928437840019867299141987093735698709730904622446421221374841797807800848400640 (-6958616850610482677444121/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_11 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3562673904950021095166429987082477519659514501093021370164111432623891462666530918952836288503908728852260106803217986881948614121760577408469015287093139699318783557048935751504394292325704873390292032418427979186431411025951208799268740368437378 (-869337605000342660700339/211859375000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_12 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3565005860669400899376080570201570828311829836875241529281250025456824035013612387295846367687301018542632701081945253451874389699656775587201140211874930394077930927632161968980377588105795568822728693979420725372178464798688269313739722260394112 (-6959252904310196492781621/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_13 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564282146681050936133829945362500415925344826679162711376816458642177411403934932203585048132092135099600511093264412148634029643531724102973232892361537078987362578919041257812739650057679805323560642705523055098831046325486575503940334174957696 (-1739460011326703286141891/423718750000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_14 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3563941895616454753410439918313399757950922739204564026528587549005990592472389350684789095832561337479760452552376881981910380322141131116412435837359275505316055009234869682658150117843865175617141598812231423455578752005626247809887806033539200 (-1391435210134138591277697/338975000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_15 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3563816740111181379286810320532379086985156789327475293472177432278887765485847577772514770754649504825877456623848467651600347169568897219772707297809531611574626121174969325256380394139665024852565816500987392305441959759173486187198556227932288 (-6956931807333923601741579/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_16 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3565004636463626087443348720055319922610739753033865186683365720227522027004365504844749110761051240620512951977017849678880489433926763918865266027654722712254413732120956324263244178382095821095815410409531095301694759077432843090439952219947271 (-3479625219129147071281947/847437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_17 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3560988173598140018753992791408963161690818592965809168323205211517962384087900067619646927484261710695595861782348561616116783499778998686082730140137718473142143457861410224612944964369520585786715869150511995746861802121836791321251951008645250 (-6951410028534280149744291/1694875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560230_18 : ReplayLeaf 134 11 := (decodeReplayLeaf 16 3564896567745337402060264692032497218375046828873700687136020130116725389231015860603005529670895283626064856884391675176377871864591592695433755902793091808442914092773973076203631807773435739587942161630334808784390402186500072777174582464266506 (-6959039523477554090657103/1694875000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560230 : ChartTree 134 11 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band1BoxCap560230_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap560230_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap560230_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band1BoxCap560230_3)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap560230_4)
                        (.leaf leaf_relativeHlawka320Band1BoxCap560230_5))))))
              (.leaf leaf_relativeHlawka320Band1BoxCap560230_6))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560230_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap560230_8)))
          (.split 0 true
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560230_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560230_10))
            (.leaf leaf_relativeHlawka320Band1BoxCap560230_11)))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560230_12)
            (.leaf leaf_relativeHlawka320Band1BoxCap560230_13))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560230_14)
            (.leaf leaf_relativeHlawka320Band1BoxCap560230_15))))
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560230_16)
        (.leaf leaf_relativeHlawka320Band1BoxCap560230_17)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560230_18)

private def supportIndex_relativeHlawka320Band1BoxCap560230 {n : ℕ} (start : ℕ) (h : start+n≤134)
    (j : Fin n) : Fin 134 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560230_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560230.support (supportIndex_relativeHlawka320Band1BoxCap560230 0 (by decide) j)).witness).Valid supportGridRelative2087d640n128 (2087/1447:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560230_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560230.support (supportIndex_relativeHlawka320Band1BoxCap560230 64 (by decide) j)).witness).Valid supportGridRelative2087d640n128 (2087/1447:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560230_through134 : ∀ j : Fin 6, ((model_relativeHlawka320Band1BoxCap560230.support (supportIndex_relativeHlawka320Band1BoxCap560230 128 (by decide) j)).witness).Valid supportGridRelative2087d640n128 (2087/1447:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560230 : ∀ j, ((model_relativeHlawka320Band1BoxCap560230.support j).witness).Valid supportGridRelative2087d640n128 (2087/1447:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560230 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560230_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560230 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560230_through128 a
    rwa [hEq] at hValid
  by_cases ht134 : j.val<134
  · let a : Fin 6 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560230 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560230_through134 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560230_0_valid : leaf_relativeHlawka320Band1BoxCap560230_0.Valid model_relativeHlawka320Band1BoxCap560230 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560230_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_1_valid : leaf_relativeHlawka320Band1BoxCap560230_1.Valid model_relativeHlawka320Band1BoxCap560230 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560230_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_2_valid : leaf_relativeHlawka320Band1BoxCap560230_2.Valid model_relativeHlawka320Band1BoxCap560230 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560230_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_3_valid : leaf_relativeHlawka320Band1BoxCap560230_3.Valid model_relativeHlawka320Band1BoxCap560230 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560230_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_4_valid : leaf_relativeHlawka320Band1BoxCap560230_4.Valid model_relativeHlawka320Band1BoxCap560230 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560230_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_5_valid : leaf_relativeHlawka320Band1BoxCap560230_5.Valid model_relativeHlawka320Band1BoxCap560230 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560230_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_6_valid : leaf_relativeHlawka320Band1BoxCap560230_6.Valid model_relativeHlawka320Band1BoxCap560230 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560230_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_7_valid : leaf_relativeHlawka320Band1BoxCap560230_7.Valid model_relativeHlawka320Band1BoxCap560230 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560230_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_8_valid : leaf_relativeHlawka320Band1BoxCap560230_8.Valid model_relativeHlawka320Band1BoxCap560230 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560230_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_9_valid : leaf_relativeHlawka320Band1BoxCap560230_9.Valid model_relativeHlawka320Band1BoxCap560230 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560230_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_10_valid : leaf_relativeHlawka320Band1BoxCap560230_10.Valid model_relativeHlawka320Band1BoxCap560230 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560230_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_11_valid : leaf_relativeHlawka320Band1BoxCap560230_11.Valid model_relativeHlawka320Band1BoxCap560230 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560230_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_12_valid : leaf_relativeHlawka320Band1BoxCap560230_12.Valid model_relativeHlawka320Band1BoxCap560230 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560230_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_13_valid : leaf_relativeHlawka320Band1BoxCap560230_13.Valid model_relativeHlawka320Band1BoxCap560230 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560230_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_14_valid : leaf_relativeHlawka320Band1BoxCap560230_14.Valid model_relativeHlawka320Band1BoxCap560230 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560230_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_15_valid : leaf_relativeHlawka320Band1BoxCap560230_15.Valid model_relativeHlawka320Band1BoxCap560230 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560230_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_16_valid : leaf_relativeHlawka320Band1BoxCap560230_16.Valid model_relativeHlawka320Band1BoxCap560230 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560230_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_17_valid : leaf_relativeHlawka320Band1BoxCap560230_17.Valid model_relativeHlawka320Band1BoxCap560230 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560230_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560230_18_valid : leaf_relativeHlawka320Band1BoxCap560230_18.Valid model_relativeHlawka320Band1BoxCap560230 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560230) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560230_18 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560230 : tree_relativeHlawka320Band1BoxCap560230.Valid model_relativeHlawka320Band1BoxCap560230 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560230_0_valid,⟨leaf_relativeHlawka320Band1BoxCap560230_1_valid,⟨leaf_relativeHlawka320Band1BoxCap560230_2_valid,⟨leaf_relativeHlawka320Band1BoxCap560230_3_valid,⟨leaf_relativeHlawka320Band1BoxCap560230_4_valid,leaf_relativeHlawka320Band1BoxCap560230_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560230_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560230_7_valid,leaf_relativeHlawka320Band1BoxCap560230_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560230_9_valid,leaf_relativeHlawka320Band1BoxCap560230_10_valid⟩,leaf_relativeHlawka320Band1BoxCap560230_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560230_12_valid,leaf_relativeHlawka320Band1BoxCap560230_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560230_14_valid,leaf_relativeHlawka320Band1BoxCap560230_15_valid⟩⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560230_16_valid,leaf_relativeHlawka320Band1BoxCap560230_17_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560230_18_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560230 (p : ℝ) (hpa : (1043/320 : ℝ)≤p) (hpb : p≤(2087/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1605864341/1355900000 : ℝ) (1531054197/677950000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560230.orders model_relativeHlawka320Band1BoxCap560230.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560230,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560230.orders model_relativeHlawka320Band1BoxCap560230.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560230.orders model_relativeHlawka320Band1BoxCap560230.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560230.caps j).Valid (1043/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560230_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_9_valid
    · exact cap_relativeHlawka320Band1BoxCap560230_10_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560230.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560230.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560230,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560230.signs i (model_relativeHlawka320Band1BoxCap560230.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560230 p (1043/320 : ℝ) (2087/640:ℚ) (2087/1447:ℚ) supportGridRelative2087d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2087d640n128,support_relativeHlawka320Band1BoxCap560230,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560230 valid_relativeHlawka320Band1BoxCap560230
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1043/320 : ℝ)≤p) (hb : p≤(2087/640 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1605864341/1355900000 : ℝ) (1531054197/677950000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560230 p ha hb X h he ht

#print axioms solution
