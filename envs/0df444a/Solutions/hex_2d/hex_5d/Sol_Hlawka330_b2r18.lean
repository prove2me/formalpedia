-- Prove2me | solution 1 for Hlawka330.b2r18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:28:01.630856+00:00
-- url     : https://prove2.me/submissions/4a89a433-05d7-45de-bff1-18b42916677a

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

def gridExponentsRelative273d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110687079735, 10110687079738), (10221730398324, 10221730398327), (10333128348750, 10333128348753),
  (10444879343477, 10444879343480), (10556981814071, 10556981814074), (10669434210821, 10669434210824), (10782235002383, 10782235002386),
  (10895382675428, 10895382675431), (11008875734293, 11008875734296), (11122712700653, 11122712700656), (11236892113195, 11236892113198),
  (11351412527295, 11351412527298), (11466272514720, 11466272514723), (11581470663317, 11581470663320), (11697005576724, 11697005576727),
  (11812875874086, 11812875874089), (11929080189772, 11929080189775), (12045617173106, 12045617173109), (12162485488100, 12162485488103),
  (12279683813197, 12279683813200), (12397210841019, 12397210841022), (12515065278118, 12515065278121), (12633245844735, 12633245844738),
  (12751751274571, 12751751274574), (12870580314552, 12870580314555), (12989731724606, 12989731724609), (13109204277448, 13109204277451),
  (13228996758361, 13228996758364), (13349107964995, 13349107964998), (13469536707153, 13469536707156), (13590281806600, 13590281806603),
  (13711342096867, 13711342096870), (13832716423056, 13832716423059), (13954403641659, 13954403641662), (14076402620373, 14076402620376),
  (14198712237925, 14198712237928), (14321331383893, 14321331383896), (14444258958543, 14444258958546), (14567493872652, 14567493872655),
  (14691035047358, 14691035047361), (14814881413987, 14814881413990), (14939031913909, 14939031913912), (15063485498375, 15063485498378),
  (15188241128375, 15188241128378), (15313297774486, 15313297774489), (15438654416732, 15438654416735), (15564310044443, 15564310044446),
  (15690263656115, 15690263656118), (15816514259278, 15816514259281), (15943060870362, 15943060870365), (16069902514569, 16069902514572),
  (16197038225744, 16197038225747), (16324467046254, 16324467046257), (16452188026864, 16452188026867), (16580200226616, 16580200226619),
  (16708502712715, 16708502712718), (16837094560413, 16837094560416), (16965974852897, 16965974852900), (17095142681176, 17095142681179),
  (17224597143975, 17224597143978), (17354337347631, 17354337347634), (17484362405983, 17484362405986), (17614671440273, 17614671440276),
  (17745263579049, 17745263579052), (17876137958059, 17876137958062), (18007293720162, 18007293720165), (18138730015226, 18138730015229),
  (18270446000042, 18270446000045), (18402440838228, 18402440838231), (18534713700140, 18534713700143), (18667263762785, 18667263762788),
  (18800090209734, 18800090209737), (18933192231036, 18933192231039), (19066569023138, 19066569023141), (19200219788799, 19200219788802),
  (19334143737010, 19334143737013), (19468340082918, 19468340082921), (19602808047746, 19602808047749), (19737546858716, 19737546858719),
  (19872555748976, 19872555748979), (20007833957525, 20007833957528), (20143380729141, 20143380729144), (20279195314309, 20279195314312),
  (20415276969152, 20415276969155), (20551624955361, 20551624955364), (20688238540131, 20688238540134), (20825116996087, 20825116996090),
  (20962259601228, 20962259601231), (21099665638853, 21099665638856), (21237334397507, 21237334397510), (21375265170911, 21375265170914),
  (21513457257906, 21513457257909), (21651909962390, 21651909962393), (21790622593260, 21790622593263), (21929594464355, 21929594464358),
  (22068824894393, 22068824894396), (22208313206924, 22208313206927), (22348058730264, 22348058730267), (22488060797449, 22488060797452),
  (22628318746177, 22628318746180), (22768831918755, 22768831918758), (22909599662049, 22909599662052), (23050621327430, 23050621327433),
  (23191896270725, 23191896270728), (23333423852170, 23333423852173), (23475203436354, 23475203436357), (23617234392179, 23617234392182),
  (23759516092806, 23759516092809), (23902047915613, 23902047915616), (24044829242146, 24044829242149), (24187859458073, 24187859458076),
  (24331137953144, 24331137953147), (24474664121143, 24474664121146), (24618437359844, 24618437359847), (24762457070971, 24762457070974),
  (24906722660155, 24906722660158), (25051233536894, 25051233536897), (25195989114508, 25195989114511), (25340988810103, 25340988810106),
  (25486232044528, 25486232044531), (25631718242341, 25631718242344), (25777446831765, 25777446831768), (25923417244651, 25923417244654),
  (26069628916444, 26069628916447), (26216081286144, 26216081286147), (26362773796268, 26362773796271), (26509705892817, 26509705892820),
  (26656877025239, 26656877025242)
]

def supportGridRelative273d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative273d80n128[i.val]!⟩

theorem supportGridValidRelative273d80n128 : supportGridRelative273d80n128.Valid (273/193:ℚ) (273/193:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (109/32 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2256762717701/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (774688990239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12256762717701/10000000000000 : ℝ) ^ (109/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12256762717701/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(109/32:ℚ)) ⟨12256762717701, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13806140698179/10000000000000 : ℝ) ^ (109/32 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13806140698179/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(109/32:ℚ)) ⟨13806140698179, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (109/32 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(22943227/18530000:ℚ),(3977563467/1853000000:ℚ),(361943/500000:ℚ),(2256762717701/10000000000000:ℚ),(774688990239/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0180_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37179/100000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_0_valid : cap_relativeHlawka330Band2Box0180_0.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_0) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(197031/100000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_1_valid : cap_relativeHlawka330Band2Box0180_1.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_1) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999000924981/5000000000000:ℚ),(356883/100000000:ℚ),(9851/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_2_valid : cap_relativeHlawka330Band2Box0180_2.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_2) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978888441109/10000000000000:ℚ),(98457/50000000:ℚ),(471489/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_3_valid : cap_relativeHlawka330Band2Box0180_3.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_3) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(197031/100000000:ℚ),(520747/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_4_valid : cap_relativeHlawka330Band2Box0180_4.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_4) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978888441109/10000000000000:ℚ),(471489/25000000:ℚ),(98457/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_5_valid : cap_relativeHlawka330Band2Box0180_5.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_5) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(520747/50000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_6_valid : cap_relativeHlawka330Band2Box0180_6.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_6) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995777689401/2000000000000:ℚ),(471489/25000000:ℚ),(1040879/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_7_valid : cap_relativeHlawka330Band2Box0180_7.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_7) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(520747/50000000:ℚ),(520747/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_8_valid : cap_relativeHlawka330Band2Box0180_8.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_8) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0180_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995777689401/2000000000000:ℚ),(1040879/100000000:ℚ),(471489/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0180_9_valid : cap_relativeHlawka330Band2Box0180_9.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0180_9) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0180 : ChartReplay 128 84 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n128 (by decide) (273/193:ℚ) 253892667784633731969343086794692532031170413226243208120987085459855820460283971555588001081069850065344222659475941474476402612369904925041385847515199882464828019467628205218184074377916664311130145012842697746050765479556285758815261476887753245764380927618184230715006096383920821243843931395219727271947310083587251280663420637039926618798625556334262645821713143964283034971559478983080712995413405773276539064937086532329576950667505382176323877668119783830686365575941789034148090836740456327286754096370913200431651638727368739935956156382204831157558774081177386670944418377418319829978711695712322252309561855903498731413776252817493449935687946530602263495061897552413630772081197661856338207174333803585151591506029552230958206203435822153241488694980200263236394165765137541768788194681293973153004424569591619953714903290706102767682223031618773846651249686688910364861695888375620650494993166141902915855079458522013829894518932003058551218734416566942607709532718563072115717702373715737758412413975741557661281403437471834293574751865011623952461379522121825328289652753128817411714005720641273407984936376462827886855500098079235480599942858966295841348666561827378878562914993001136816094662108152612034487287187612662434758114546275524597595474602367931992167433943960752927066014961950675133985088665285132680441170014489823855478389172756990157151925213536883231033790501999931508952992149288454722394898120192375324844011528057293279509100981974613085420036801254891168790269712957337165183416576897754788540260923884207030808343670790082081847010761858005088649127845822723125198124764264913356796603231323029530478840645898566008110250155721655343043125166052352899053696026199575860930807444881678647973857705433763870973325854209369668918831802631990287847773145371354862801780705787104820778627093354216163138472940335374820329521252209926275216828635951028800617983419051959925575697180144685732741804740132185172418840765912683656388594815422769639172799529532776789201532185012655610346811135796356263173853556833605125130715528705238849380809770875164387274378559501001555635885425165201932057429169879170358616109148676195219974874323640376 j.val
  caps := ![cap_relativeHlawka330Band2Box0180_0,cap_relativeHlawka330Band2Box0180_1,cap_relativeHlawka330Band2Box0180_2,cap_relativeHlawka330Band2Box0180_3,cap_relativeHlawka330Band2Box0180_4,cap_relativeHlawka330Band2Box0180_5,cap_relativeHlawka330Band2Box0180_6,cap_relativeHlawka330Band2Box0180_7,cap_relativeHlawka330Band2Box0180_8,cap_relativeHlawka330Band2Box0180_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0180_0 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3844759671273080897857306140606951777647392339519697795096682323798557536159981623272265785316409671774378120958923063589462377257539451557806305701280506856563499608790538792111342330858648435048688304484768736949068638217498889946501064698638465 (-2051395176670458629792619/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_1 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3845385370658653836817767220509390782017753250755679795835911543860437982778039622752426658825055123596615412423293572476450544147238704557773235097589573778630553506678560110349950100002155424171562748620720205819594960741455595565711556522881282 (-1025864510359331318841429/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_2 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3840082501946249162108958929929809789559120345866803628090852130661544945239387264241758137845896990277162968718663133307850071290484805842217580221367191465633886387509686499735468617192663750738965362596649723474162251586349476053441280903819521 (-4097799362172470044709709/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_3 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3845383260857211499205837310178861013607441122438615661974267661336581951083789500182666379333796824753122750463254235355453310164112777853795835350689335875619486210979659984151591184308778721748327041849770503713256835495886634694579139029840129 (-4103455785745664841659709/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_4 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3844429396183201956496316802937057469525461552864429019684802095407509706887780199434148008204049368676383127512256808987832665817132422145637722340937645066298104642820010125228873673417753536672996295557024246739719871459565561142128557463072896 (-4102438086370842584459709/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_5 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3843685235353720100926232597433099632100363283939667090883447044394141657180179672989791897766307984202343741151817938659664798446236073507810842189772393827621081033838730243061847194968308535892934474109671638156422997576233099052224553890422912 (-410164385521560026816709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_6 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3841501095969912731947550851305306933073977774570396858161531264888251872624098216759438099421706470008148764361699751278208535129625094004413383973659887113667251044639960165015155637351799391548250400305437201317371800526985239167279581654495493 (-4099313089914714842691561/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_7 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3845278161489100084340795271720021146606312090566064366078538569672311926204542184063908748216004387706529510785942068774506538291816661742045868907683527718135177688789636325653372000434095879547777130686591327944933866996925517136839260804821254 (-820668738120379189041219/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_8 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3843085140101692361689494631019616264179542574276399605501455105373709356223399416153901042661900252154131611531681828309140138444770154232753576708662908109747598151736040377013062884366381108296889025259577388281497723040480644420022095919788294 (-4101003459872539187691333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_9 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3845388808853595140261549980655902400727638273768620850082936912497744224520645764901010078063677845465260511909889912471861919771440964403654365920672441779401576206522260909919887288771578646427863888749610961492248729286274327826627856373928066 (-4103461722471187772241333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_10 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3840665953209125599504797049344299481540269285129535353960059500143385671219947178649853120826174435677198341720639477191393738713754268371802512897695059180632342134653468859615486218173549793641886291552880524201385239086327896592309034291474562 (-4098421951789295310154809/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0180_11 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3842607647755663331250164561936352281532911689640841893826051302155175982445898154295104810611039452289622508670454116315447165409601315075652593800685138858704366997242452801331081032956874815349793481732623371364294359636762971711444425390211202 (-4100493935843621827954809/926500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0180 : ChartTree 84 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0180_0)
                (.leaf leaf_relativeHlawka330Band2Box0180_1))
              (.leaf leaf_relativeHlawka330Band2Box0180_2))
            (.leaf leaf_relativeHlawka330Band2Box0180_3))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0180_4)
              (.leaf leaf_relativeHlawka330Band2Box0180_5))
            (.leaf leaf_relativeHlawka330Band2Box0180_6)))
        (.leaf leaf_relativeHlawka330Band2Box0180_7))
      (.leaf leaf_relativeHlawka330Band2Box0180_8))
    (.split 2 true
      (.split 1 true
        (.leaf leaf_relativeHlawka330Band2Box0180_9)
        (.leaf leaf_relativeHlawka330Band2Box0180_10))
      (.leaf leaf_relativeHlawka330Band2Box0180_11))

private def supportIndex_relativeHlawka330Band2Box0180 {n : ℕ} (start : ℕ) (h : start+n≤84)
    (j : Fin n) : Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0180_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0180.support (supportIndex_relativeHlawka330Band2Box0180 0 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0180_through84 : ∀ j : Fin 20, ((model_relativeHlawka330Band2Box0180.support (supportIndex_relativeHlawka330Band2Box0180 64 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0180 : ∀ j, ((model_relativeHlawka330Band2Box0180.support j).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0180 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0180_through64 a
    rwa [hEq] at hValid
  by_cases ht84 : j.val<84
  · let a : Fin 20 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0180 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0180_through84 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0180_0_valid : leaf_relativeHlawka330Band2Box0180_0.Valid model_relativeHlawka330Band2Box0180 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0180_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_1_valid : leaf_relativeHlawka330Band2Box0180_1.Valid model_relativeHlawka330Band2Box0180 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0180_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_2_valid : leaf_relativeHlawka330Band2Box0180_2.Valid model_relativeHlawka330Band2Box0180 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0180_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_3_valid : leaf_relativeHlawka330Band2Box0180_3.Valid model_relativeHlawka330Band2Box0180 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0180_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_4_valid : leaf_relativeHlawka330Band2Box0180_4.Valid model_relativeHlawka330Band2Box0180 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0180_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_5_valid : leaf_relativeHlawka330Band2Box0180_5.Valid model_relativeHlawka330Band2Box0180 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0180_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_6_valid : leaf_relativeHlawka330Band2Box0180_6.Valid model_relativeHlawka330Band2Box0180 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0180_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_7_valid : leaf_relativeHlawka330Band2Box0180_7.Valid model_relativeHlawka330Band2Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0180_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_8_valid : leaf_relativeHlawka330Band2Box0180_8.Valid model_relativeHlawka330Band2Box0180 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0180_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_9_valid : leaf_relativeHlawka330Band2Box0180_9.Valid model_relativeHlawka330Band2Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0180_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_10_valid : leaf_relativeHlawka330Band2Box0180_10.Valid model_relativeHlawka330Band2Box0180 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0180_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0180_11_valid : leaf_relativeHlawka330Band2Box0180_11.Valid model_relativeHlawka330Band2Box0180 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0180) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0180_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0180 : tree_relativeHlawka330Band2Box0180.Valid model_relativeHlawka330Band2Box0180 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0180_0_valid,leaf_relativeHlawka330Band2Box0180_1_valid⟩,leaf_relativeHlawka330Band2Box0180_2_valid⟩,leaf_relativeHlawka330Band2Box0180_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0180_4_valid,leaf_relativeHlawka330Band2Box0180_5_valid⟩,leaf_relativeHlawka330Band2Box0180_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0180_7_valid⟩,leaf_relativeHlawka330Band2Box0180_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0180_9_valid,leaf_relativeHlawka330Band2Box0180_10_valid⟩,leaf_relativeHlawka330Band2Box0180_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0180 (p : ℝ) (hpa : (109/32 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0180.orders model_relativeHlawka330Band2Box0180.signs := by
    simpa only [model_relativeHlawka330Band2Box0180,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0180.orders model_relativeHlawka330Band2Box0180.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0180.orders model_relativeHlawka330Band2Box0180.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0180.caps j).Valid (109/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0180_0_valid
    · exact cap_relativeHlawka330Band2Box0180_1_valid
    · exact cap_relativeHlawka330Band2Box0180_2_valid
    · exact cap_relativeHlawka330Band2Box0180_3_valid
    · exact cap_relativeHlawka330Band2Box0180_4_valid
    · exact cap_relativeHlawka330Band2Box0180_5_valid
    · exact cap_relativeHlawka330Band2Box0180_6_valid
    · exact cap_relativeHlawka330Band2Box0180_7_valid
    · exact cap_relativeHlawka330Band2Box0180_8_valid
    · exact cap_relativeHlawka330Band2Box0180_9_valid
  have hExtra : model_relativeHlawka330Band2Box0180.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0180.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0180,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0180.signs i (model_relativeHlawka330Band2Box0180.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0180 p (109/32 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n128,support_relativeHlawka330Band2Box0180,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0180 valid_relativeHlawka330Band2Box0180
private def model_relativeHlawka330Band2Box0181 : ChartReplay 128 51 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n128 (by decide) (273/193:ℚ) 542521775489128059331246343143057555546942352235188431567494099077701982418934692040162799506080823126868494219200616008016663019119860117938173210560417086501768232522625347225561361161143457217715402171725082753780906590676066123016947855622583825675718276490825597123695670723651455571159569313696414777704657238144364656163686162800890415178936412031747762030335226654050965823511119894577670320519861659156962739166220191909178474520509654061098071407810995129666345364660215794652451242802929810077181715940217730949791329578281141250682767045258208587871564901783388565338714432611660278239872669348261719658206050652698780184837965385399182344204571546624497647466053804572470062851478108339858746974185728202140072592250047181347912089833103691099583070971844544392855585837518083523697364448311104099408520606156749258182711154443528861515098719319564757423110256437422824377516955062239173441064462761188648952273750588681079870530948644262047682929062727228033197881666353996349500949317384176238559795895920895567106299645216888558534410934380392091904564847054459012872781856980921998471589906712287483630135833572995849289519737776619964268903309472498227752347402049806474692769768032018321344161985873286293382667538753154193715448484247272447775945103743011623838693895294840900729124229871279670927736 j.val
  caps := ![cap_relativeHlawka330Band2Box0180_1,cap_relativeHlawka330Band2Box0180_3,cap_relativeHlawka330Band2Box0180_5,cap_relativeHlawka330Band2Box0180_4,cap_relativeHlawka330Band2Box0180_6,cap_relativeHlawka330Band2Box0180_7,cap_relativeHlawka330Band2Box0180_9,cap_relativeHlawka330Band2Box0180_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0181_0 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3845340934593721970266085714764676873847126287949706101033632454220635037389644209668382817191660520569093951767224193536942065337355568082678559759038494751888321089302072494593351538472941062498085484763600720660403489882454431087214910937837824 (-4103410618708649277427857/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_1 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3840471434725591445315583563330900472495270314657366416037080902409408790732682347410270446027713044259676768393954018406153463722046178051493157350941524226833353913708049180333449505986074544105418115780047852766920500210148618380463983171547392 (-2049107188524402570167619/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_2 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3845310824341048127426554653691019516588407864256853342199602355593392213194747958755316652917312869877879505052681703028283779054432872773432515868943462720032267427298463263066363641692173840654596970745420272939550658005156746880547429056065792 (-410337853576939558316709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_3 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3843963025876871283415329071703461975647852061013671621537571786143402940444505431010862624293026507758085792464141284037379639813941299077340799702656851120511125993231672925608436658653123515352451558434498084541008352971610888980378014447612034 (-410194026700504824461709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_4 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3843763506382512049893789929755625441866953099753309244555175146543657641470153336663504704451492571464496907271413989422505607771135254439662496213163009265092946935258152653019689403749121843286132460246844318121028701697249540276431584840462595 (-4101727306812442848141333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_5 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3845215023727438893259353467102737769086779672702807635536598035711960009277645603918483517826798897381934269780030212286586281631125811339748734222732332137904163453946403124182156040589098470777874912742399327063648818282898330403341135382220928 (-4103276273588161843191333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_6 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3843818543548515063752606623827004855084123987922103713778814226781392630278947515069194536190952829460269244398280741270195119647500701588210497392337692374036385110719202484437570765497864095439824574261685349422408850065275318849999026068451456 (-820357219206590477834637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_7 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3843369312123031112031912968725220341780138863125847993049527509913622266302286382750119219820082491199153571700098870615730930462002591890170034463878263066003258015211572111787926046899734597082593929758538747666032430679279781434334283941421184 (-4101306713296766656804809/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0181_8 : ReplayLeaf 51 8 := (decodeReplayLeaf 16 3844061405136687332728175735225586662332604178518978289918424094990038982550596947992535168610510181176940343683528265925198450996782597721917650027570225701540707512675785439005156113340602914557583713580166322428952600316859825590903409377882375 (-4102045250232113821491333/926500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0181 : ChartTree 51 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0181_0)
              (.leaf leaf_relativeHlawka330Band2Box0181_1))
            (.leaf leaf_relativeHlawka330Band2Box0181_2))
          (.leaf leaf_relativeHlawka330Band2Box0181_3))
        (.leaf leaf_relativeHlawka330Band2Box0181_4))
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0181_5)
          (.leaf leaf_relativeHlawka330Band2Box0181_6))
        (.leaf leaf_relativeHlawka330Band2Box0181_7)))
    (.leaf leaf_relativeHlawka330Band2Box0181_8)

private theorem support_relativeHlawka330Band2Box0181 : ∀ j, ((model_relativeHlawka330Band2Box0181.support j).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0181_0_valid : leaf_relativeHlawka330Band2Box0181_0.Valid model_relativeHlawka330Band2Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0181_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_1_valid : leaf_relativeHlawka330Band2Box0181_1.Valid model_relativeHlawka330Band2Box0181 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0181_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_2_valid : leaf_relativeHlawka330Band2Box0181_2.Valid model_relativeHlawka330Band2Box0181 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0181_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_3_valid : leaf_relativeHlawka330Band2Box0181_3.Valid model_relativeHlawka330Band2Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0181_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_4_valid : leaf_relativeHlawka330Band2Box0181_4.Valid model_relativeHlawka330Band2Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0181_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_5_valid : leaf_relativeHlawka330Band2Box0181_5.Valid model_relativeHlawka330Band2Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0181_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_6_valid : leaf_relativeHlawka330Band2Box0181_6.Valid model_relativeHlawka330Band2Box0181 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0181_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_7_valid : leaf_relativeHlawka330Band2Box0181_7.Valid model_relativeHlawka330Band2Box0181 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0181_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0181_8_valid : leaf_relativeHlawka330Band2Box0181_8.Valid model_relativeHlawka330Band2Box0181 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0181) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0181_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0181 : tree_relativeHlawka330Band2Box0181.Valid model_relativeHlawka330Band2Box0181 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0181_0_valid,leaf_relativeHlawka330Band2Box0181_1_valid⟩,leaf_relativeHlawka330Band2Box0181_2_valid⟩,leaf_relativeHlawka330Band2Box0181_3_valid⟩,leaf_relativeHlawka330Band2Box0181_4_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0181_5_valid,leaf_relativeHlawka330Band2Box0181_6_valid⟩,leaf_relativeHlawka330Band2Box0181_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0181_8_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0181 (p : ℝ) (hpa : (109/32 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0181.orders model_relativeHlawka330Band2Box0181.signs := by
    simpa only [model_relativeHlawka330Band2Box0181,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0181.orders model_relativeHlawka330Band2Box0181.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0181.orders model_relativeHlawka330Band2Box0181.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0181.caps j).Valid (109/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0180_1_valid
    · exact cap_relativeHlawka330Band2Box0180_3_valid
    · exact cap_relativeHlawka330Band2Box0180_5_valid
    · exact cap_relativeHlawka330Band2Box0180_4_valid
    · exact cap_relativeHlawka330Band2Box0180_6_valid
    · exact cap_relativeHlawka330Band2Box0180_7_valid
    · exact cap_relativeHlawka330Band2Box0180_9_valid
    · exact cap_relativeHlawka330Band2Box0180_8_valid
  have hExtra : model_relativeHlawka330Band2Box0181.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0181.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0181,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0181.signs i (model_relativeHlawka330Band2Box0181.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0181 p (109/32 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n128,support_relativeHlawka330Band2Box0181,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0181 valid_relativeHlawka330Band2Box0181
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (109/32 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0180 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0181 p ha hb X h he ht

#print axioms solution
