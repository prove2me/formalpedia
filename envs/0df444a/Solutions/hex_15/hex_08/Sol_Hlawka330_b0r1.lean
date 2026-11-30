-- Prove2me | solution 1 for Hlawka330.b0r1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:06:14.352525+00:00
-- url     : https://prove2.me/submissions/3c75c1ac-b03f-46e4-a67e-144d1036f15a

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

def gridExponentsRelative1057d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224850529954, 10224850529957), (10451208110509, 10451208110512), (10679059778369, 10679059778372),
  (10908392874217, 10908392874220), (11139195031202, 11139195031205), (11371454164031, 11371454164034), (11605158458612, 11605158458615),
  (11840296362224, 11840296362227), (12076856574172, 12076856574175), (12314828036900, 12314828036903), (12554199927540, 12554199927543),
  (12794961649851, 12794961649854), (13037102826551, 13037102826554), (13280613291997, 13280613292000), (13525483085202, 13525483085205),
  (13771702443171, 13771702443174), (14019261794532, 14019261794535), (14268151753448, 14268151753451), (14518363113798, 14518363113801),
  (14769886843602, 14769886843605), (15022714079694, 15022714079697), (15276836122606, 15276836122609), (15532244431673, 15532244431676),
  (15788930620341, 15788930620344), (16046886451659, 16046886451662), (16306103833953, 16306103833956), (16566574816679, 16566574816682),
  (16828291586430, 16828291586433), (17091246463105, 17091246463108), (17355431896218, 17355431896221), (17620840461356, 17620840461359),
  (17887464856762, 17887464856765), (18155297900055, 18155297900058), (18424332525056, 18424332525059), (18694561778746, 18694561778749),
  (18965978818326, 18965978818329), (19238576908378, 19238576908381), (19512349418134, 19512349418137), (19787289818840, 19787289818843),
  (20063391681205, 20063391681208), (20340648672942, 20340648672945), (20619054556398, 20619054556401), (20898603186251, 20898603186254),
  (21179288507296, 21179288507299), (21461104552300, 21461104552303), (21744045439924, 21744045439927), (22028105372716, 22028105372719),
  (22313278635170, 22313278635173), (22599559591844, 22599559591847), (22886942685537, 22886942685540), (23175422435526, 23175422435529),
  (23464993435858, 23464993435861), (23755650353688, 23755650353691), (24047387927677, 24047387927680), (24340200966435, 24340200966438),
  (24634084347004, 24634084347007), (24929033013399, 24929033013402), (25225041975181, 25225041975184), (25522106306078, 25522106306081),
  (25820221142643, 25820221142646), (26119381682950, 26119381682953), (26419583185333, 26419583185336), (26720820967154, 26720820967157),
  (27023090403609, 27023090403612)
]

def supportGridRelative1057d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1057d320n64[i.val]!⟩

theorem supportGridValidRelative1057d320n64 : supportGridRelative1057d320n64.Valid (1057/737:ℚ) (1057/737:ℚ) := by
  decide +kernel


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
private def cap_relativeHlawka330Band0Box0010_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1250000000121/1250000000000:ℚ),(126821/50000000:ℚ),(25761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_0_valid : cap_relativeHlawka330Band0Box0010_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_1_valid : cap_relativeHlawka330Band0Box0010_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1999494701887/2000000000000:ℚ),(253623/100000000:ℚ),(455761/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_2_valid : cap_relativeHlawka330Band0Box0010_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(531341897/5000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000121/1250000000000:ℚ),(25761/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_3_valid : cap_relativeHlawka330Band0Box0010_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999494701887/2000000000000:ℚ),(455761/100000000:ℚ),(253623/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_4_valid : cap_relativeHlawka330Band0Box0010_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_4) (p:=(33/10:ℚ)) (caps:=![⟨(531341897/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(531341897/5000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_5_valid : cap_relativeHlawka330Band0Box0010_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_6_valid : cap_relativeHlawka330Band0Box0010_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_7_valid : cap_relativeHlawka330Band0Box0010_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_8_valid : cap_relativeHlawka330Band0Box0010_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_9_valid : cap_relativeHlawka330Band0Box0010_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_9) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_10_valid : cap_relativeHlawka330Band0Box0010_10.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_10) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0010_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0010_11_valid : cap_relativeHlawka330Band0Box0010_11.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0010_11) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0010 : ChartReplay 64 74 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1057d320n64 (by decide) (1057/737:ℚ) 32332370733824954439565218630852849640586567083364178654208728671320996624155766251281526133033190685994949557283968066620755412155776875450765808140548572795297692856945961495289744830751075346381842884217704913923087249382527944416607898602688724245763990871874588127032391804696389055690160084069966769946458489072309426930745392027600720883185595594087423843025713378399377101867776345566324288037993977108876141417096214132987252466331895461810079830252299239724960791826626328671786518125746568438319128708277573295733067180353990050261999276108033164740150062374036630938097067644988061153940155238692312034577024328508355224108868433354523181068273085720874450655926157375860700177138156486604967579172303733718968592318815651946120402335049179568882376224261108285391415020884976905600540339550291200055190982071386452784044182532986903973878524823105436911722804698080212158321590727130021409613524358001172658846487779849795112696280641595207720859489809456890920430933325596072418254398260978935192571459490029217732150085420868103339544796852796189922377390996627973657182382437129363801844866427063712156703369538329630486195317814442380251461350997967747886345006448803915518220344316763862917857864172410238835336686141009587003668416247728642089676850397009994017201450329015287812558409739765321981267835624766168846765565603216505720991900925858866203799630422221243177578333936209148748276639854495420289020952506163271789286326607412333565968220551272678074362092086418355753150462553854586760230342399311562443888479349483300161867714500882634859718672490024245387805877924821558945174362060578876747282468307227753842565172640815163408101671953832473450017238169334254206369672419041252056275746658786103893851470109849281669178405983464933299890448603003748924330361179971150595165450970051732473329968451069305928206968619291615995116555394967995345495950074621485053628915127510171726434047 j.val
  caps := ![cap_relativeHlawka330Band0Box0010_0,cap_relativeHlawka330Band0Box0010_1,cap_relativeHlawka330Band0Box0010_2,cap_relativeHlawka330Band0Box0010_3,cap_relativeHlawka330Band0Box0010_4,cap_relativeHlawka330Band0Box0010_5,cap_relativeHlawka330Band0Box0010_6,cap_relativeHlawka330Band0Box0010_7,cap_relativeHlawka330Band0Box0010_8,cap_relativeHlawka330Band0Box0010_9,cap_relativeHlawka330Band0Box0010_10,cap_relativeHlawka330Band0Box0010_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0010_0 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3641813051918135701618036431371471272821714168094002716140287034864532635665199122895919567010019706488398259342544686634253459946962597948195001617248699662508227193968704160787100413284601486668259737120854823275300671292651334015717588905398403 (-2097260379291631389/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_1 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3641589022261349883022397657878919209371364134427248113773504383873666678480497853173529021253857400982876562326393035710610055498969574784014698941620811551268943783785113207161528418767397443767782712131702261127509780691193607027211022664630530 (-2097131354030582889/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_2 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3642020515726564900783270244430177576109907251219337852143988283681004743335458910700955786897002544122128444631817684790815898384806130577581682257270817494261698898050333927828049237738399845786701346720707027936988473726580627648374193300603138 (-41947597437411819/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_3 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3637123536345830962459485063479187031352252085945136410802173732622028639271708166866267235295153209041800490569475651577477464397978915554906029748239557711969028447083328056674930803641437467542641138026516939486912172076656012035338666053370113 (-41891195216792703/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_4 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3641968994896298826530839680969421568518893411616458338349958221256684703184686690022928351139295300575284250967950092687969672820683741220482486938427823691275120432642960256856565720147429181607227711430272756372585520656505446516886362629767425 (-419470034744097813/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_5 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3640783130204501267572416390731144260539507740066025444251860216952672297579070311691373962544681976355608465049083128755584869006936186471120482753743842045953278198357555523066580663887864094130001443133076127957673771358419788793113252655124610 (-419333447405854017/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_6 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3641005024012914361968384428126439652314395796020685719855868141976543623570233506974738633834713150892199223365276130110964184917476948535579895415745038016628234519166684515282690426107518098360790961480365140459573111812523687710411452814885128 (-1048397507985375687/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_7 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3639400871650110426991273631884302107715294387287191786295904362197745134615609212783042044148364902529153072606366437293845103550894632399088062834648455248246548071084204823382896401518676537267161988646031732952510647855737320445619472661905672 (-20958712309408269/5000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_8 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3641065088236672623319803309919267496753347148533601748620331729615453825447679248273999903255612523191561145748495213443836673839552712982000952061283433702625665776866003505384620685816038767753954457756673820832673302955962697899490605046730880 (-419365927572821517/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_9 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3635635657484700233159215997522079841560654729999524539330231671309920113431586266793393332387805108802086641344716396554257208893707664310015123476080256740987935364233827344968468115487309183386724790377388839110287577972513526358175263652814976 (-41874058735195383/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_10 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3640533678742689932214485475269462347320413159594388451114602041493546363955932898168214160100915055827119074218755956742081539854234851743716195726267215412075731780249103275255264497902110931716528952175247177747395415243535648722245306410487936 (-2096523595084501239/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_11 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3639096956054786589590605921580875758274597838081293111083391070065359841344492496352382174799411088142382053308078251631046113208419665045260667146758371255040677691207242524720842221884958607415230730321631780240876746572445083059858723060936832 (-523924050879660333/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0010_12 : ReplayLeaf 74 12 := (decodeReplayLeaf 16 3639474141668077962660193020326654503461435344337873552744684375824539213605372238120117456593859790301723336400447280924202197165349081125731465894799502041501334344556433950989688069326504400199508226063419874247896345488150954903630186314702976 (-4093580982853923/976562500000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0010 : ChartTree 74 12 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band0Box0010_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0010_1)
                  (.leaf leaf_relativeHlawka330Band0Box0010_2)))
              (.leaf leaf_relativeHlawka330Band0Box0010_3))
            (.leaf leaf_relativeHlawka330Band0Box0010_4))
          (.leaf leaf_relativeHlawka330Band0Box0010_5))
        (.leaf leaf_relativeHlawka330Band0Box0010_6))
      (.leaf leaf_relativeHlawka330Band0Box0010_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0010_8)
            (.leaf leaf_relativeHlawka330Band0Box0010_9))
          (.leaf leaf_relativeHlawka330Band0Box0010_10))
        (.leaf leaf_relativeHlawka330Band0Box0010_11))
      (.leaf leaf_relativeHlawka330Band0Box0010_12))

private def supportIndex_relativeHlawka330Band0Box0010 {n : ℕ} (start : ℕ) (h : start+n≤74)
    (j : Fin n) : Fin 74 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0010_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0010.support (supportIndex_relativeHlawka330Band0Box0010 0 (by decide) j)).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0010_through74 : ∀ j : Fin 10, ((model_relativeHlawka330Band0Box0010.support (supportIndex_relativeHlawka330Band0Box0010 64 (by decide) j)).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0010 : ∀ j, ((model_relativeHlawka330Band0Box0010.support j).witness).Valid supportGridRelative1057d320n64 (1057/737:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0010 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0010_through64 a
    rwa [hEq] at hValid
  by_cases ht74 : j.val<74
  · let a : Fin 10 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0010 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0010_through74 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0010_0_valid : leaf_relativeHlawka330Band0Box0010_0.Valid model_relativeHlawka330Band0Box0010 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0010_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_1_valid : leaf_relativeHlawka330Band0Box0010_1.Valid model_relativeHlawka330Band0Box0010 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0010_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_2_valid : leaf_relativeHlawka330Band0Box0010_2.Valid model_relativeHlawka330Band0Box0010 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0010_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_3_valid : leaf_relativeHlawka330Band0Box0010_3.Valid model_relativeHlawka330Band0Box0010 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0010_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_4_valid : leaf_relativeHlawka330Band0Box0010_4.Valid model_relativeHlawka330Band0Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0010_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_5_valid : leaf_relativeHlawka330Band0Box0010_5.Valid model_relativeHlawka330Band0Box0010 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0010_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_6_valid : leaf_relativeHlawka330Band0Box0010_6.Valid model_relativeHlawka330Band0Box0010 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0010_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_7_valid : leaf_relativeHlawka330Band0Box0010_7.Valid model_relativeHlawka330Band0Box0010 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0010_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_8_valid : leaf_relativeHlawka330Band0Box0010_8.Valid model_relativeHlawka330Band0Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0010_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_9_valid : leaf_relativeHlawka330Band0Box0010_9.Valid model_relativeHlawka330Band0Box0010 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0010_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_10_valid : leaf_relativeHlawka330Band0Box0010_10.Valid model_relativeHlawka330Band0Box0010 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0010_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_11_valid : leaf_relativeHlawka330Band0Box0010_11.Valid model_relativeHlawka330Band0Box0010 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0010_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0010_12_valid : leaf_relativeHlawka330Band0Box0010_12.Valid model_relativeHlawka330Band0Box0010 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0010) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0010_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0010 : tree_relativeHlawka330Band0Box0010.Valid model_relativeHlawka330Band0Box0010 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0010_0_valid,⟨leaf_relativeHlawka330Band0Box0010_1_valid,leaf_relativeHlawka330Band0Box0010_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0010_3_valid⟩,leaf_relativeHlawka330Band0Box0010_4_valid⟩,leaf_relativeHlawka330Band0Box0010_5_valid⟩,leaf_relativeHlawka330Band0Box0010_6_valid⟩,leaf_relativeHlawka330Band0Box0010_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0010_8_valid,leaf_relativeHlawka330Band0Box0010_9_valid⟩,leaf_relativeHlawka330Band0Box0010_10_valid⟩,leaf_relativeHlawka330Band0Box0010_11_valid⟩,leaf_relativeHlawka330Band0Box0010_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0010 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(1057/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0010.orders model_relativeHlawka330Band0Box0010.signs := by
    simpa only [model_relativeHlawka330Band0Box0010,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0010.orders model_relativeHlawka330Band0Box0010.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0010.orders model_relativeHlawka330Band0Box0010.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0010.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0010_0_valid
    · exact cap_relativeHlawka330Band0Box0010_1_valid
    · exact cap_relativeHlawka330Band0Box0010_2_valid
    · exact cap_relativeHlawka330Band0Box0010_3_valid
    · exact cap_relativeHlawka330Band0Box0010_4_valid
    · exact cap_relativeHlawka330Band0Box0010_5_valid
    · exact cap_relativeHlawka330Band0Box0010_6_valid
    · exact cap_relativeHlawka330Band0Box0010_7_valid
    · exact cap_relativeHlawka330Band0Box0010_8_valid
    · exact cap_relativeHlawka330Band0Box0010_9_valid
    · exact cap_relativeHlawka330Band0Box0010_10_valid
    · exact cap_relativeHlawka330Band0Box0010_11_valid
  have hExtra : model_relativeHlawka330Band0Box0010.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0010.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0010,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0010.signs i (model_relativeHlawka330Band0Box0010.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0010 p (33/10 : ℝ) (1057/320:ℚ) (1057/737:ℚ) supportGridRelative1057d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1057d320n64,support_relativeHlawka330Band0Box0010,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0010 valid_relativeHlawka330Band0Box0010
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(1057/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0010 p ha hb X h he ht

#print axioms solution
