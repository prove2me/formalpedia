-- Prove2me | solution 1 for Hlawka330.b2r19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:28:36.753359+00:00
-- url     : https://prove2.me/submissions/89b7068e-7b70-46c9-a6af-5600a4657dbf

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
private def cap_relativeHlawka330Band2Box0190_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(197031/100000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_0_valid : cap_relativeHlawka330Band2Box0190_0.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_0) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37179/100000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_1_valid : cap_relativeHlawka330Band2Box0190_1.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_1) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999000924981/5000000000000:ℚ),(356883/100000000:ℚ),(9851/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_2_valid : cap_relativeHlawka330Band2Box0190_2.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_2) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999000924981/5000000000000:ℚ),(356883/100000000:ℚ),(37177/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_3_valid : cap_relativeHlawka330Band2Box0190_3.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_3) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9996849949551/10000000000000:ℚ),(356863/100000000:ℚ),(221501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_4_valid : cap_relativeHlawka330Band2Box0190_4.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_4) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(156218778927/156250000000:ℚ),(356883/100000000:ℚ),(7013/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_5_valid : cap_relativeHlawka330Band2Box0190_5.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_5) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(18664781/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997813343181/10000000000000:ℚ),(356881/100000000:ℚ),(3367/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_6_valid : cap_relativeHlawka330Band2Box0190_6.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_6) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_7 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9997695961931/10000000000000:ℚ),(221501/100000000:ℚ),(221501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_7_valid : cap_relativeHlawka330Band2Box0190_7.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_7) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_8 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9998659399431/10000000000000:ℚ),(27689/12500000:ℚ),(3367/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_8_valid : cap_relativeHlawka330Band2Box0190_8.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_8) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_9 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1999224252869/2000000000000:ℚ),(1969/400000:ℚ),(67329/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_9_valid : cap_relativeHlawka330Band2Box0190_9.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_9) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_10 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(1999240219119/2000000000000:ℚ),(1969/400000:ℚ),(41783/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_10_valid : cap_relativeHlawka330Band2Box0190_10.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_10) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(18664781/2500000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(148546951/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_11 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(19991923333811/20000000000000:ℚ),(492243/100000000:ℚ),(743/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_11_valid : cap_relativeHlawka330Band2Box0190_11.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_11) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_12 : RectangleCap := ⟨⟨(1/16:ℚ),(5/64:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9998022299431/10000000000000:ℚ),(169287/100000000:ℚ),(221501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_12_valid : cap_relativeHlawka330Band2Box0190_12.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_12) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_13 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(19994413100499/20000000000000:ℚ),(54743/20000000:ℚ),(110743/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_13_valid : cap_relativeHlawka330Band2Box0190_13.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_13) (p:=(109/32:ℚ)) (caps:=![⟨(1692645617/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_14 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(19993492315061/20000000000000:ℚ),(102141/25000000:ℚ),(743/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_14_valid : cap_relativeHlawka330Band2Box0190_14.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_14) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_15 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(19989831489411/20000000000000:ℚ),(287961/50000000:ℚ),(92861/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_15_valid : cap_relativeHlawka330Band2Box0190_15.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_15) (p:=(109/32:ℚ)) (caps:=![⟨(5324939311/10000000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(148546951/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_16 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9995158155801/10000000000000:ℚ),(19689/4000000:ℚ),(27683/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_16_valid : cap_relativeHlawka330Band2Box0190_16.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_16) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_17 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9994312280801/10000000000000:ℚ),(89201/25000000:ℚ),(19689/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_17_valid : cap_relativeHlawka330Band2Box0190_17.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_17) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_18 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996849949551/10000000000000:ℚ),(221501/100000000:ℚ),(356863/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_18_valid : cap_relativeHlawka330Band2Box0190_18.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_18) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_19 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(9995484443301/10000000000000:ℚ),(19689/4000000:ℚ),(84629/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_19_valid : cap_relativeHlawka330Band2Box0190_19.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_19) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1692645617/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_20 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(9998022299431/10000000000000:ℚ),(221501/100000000:ℚ),(169287/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_20_valid : cap_relativeHlawka330Band2Box0190_20.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_20) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_21 : RectangleCap := ⟨⟨(1/16:ℚ),(5/64:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(19995065722543/20000000000000:ℚ),(42319/25000000:ℚ),(54743/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_21_valid : cap_relativeHlawka330Band2Box0190_21.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_21) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_22 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(4998134447781/5000000000000:ℚ),(8171/2000000:ℚ),(84629/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_22_valid : cap_relativeHlawka330Band2Box0190_22.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_22) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_23 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(19993434425499/20000000000000:ℚ),(273697/100000000:ℚ),(273697/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_23_valid : cap_relativeHlawka330Band2Box0190_23.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_23) (p:=(109/32:ℚ)) (caps:=![⟨(1692645617/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_24 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(19994413100499/20000000000000:ℚ),(110743/50000000:ℚ),(54743/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_24_valid : cap_relativeHlawka330Band2Box0190_24.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_24) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_25 : RectangleCap := ⟨⟨(7/64:ℚ),(1/8:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(9994438655801/10000000000000:ℚ),(575901/100000000:ℚ),(10577/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_25_valid : cap_relativeHlawka330Band2Box0190_25.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_25) (p:=(109/32:ℚ)) (caps:=![⟨(5324939311/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1692645617/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_26 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(5/64:ℚ),(3/32:ℚ)⟩,⟨(19989338045249/20000000000000:ℚ),(246097/50000000:ℚ),(273669/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_26_valid : cap_relativeHlawka330Band2Box0190_26.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_26) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_27 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9995158155801/10000000000000:ℚ),(27683/12500000:ℚ),(19689/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_27_valid : cap_relativeHlawka330Band2Box0190_27.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_27) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_28 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994312280801/10000000000000:ℚ),(19689/4000000:ℚ),(89201/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_28_valid : cap_relativeHlawka330Band2Box0190_28.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_28) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_29 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9992621287723/10000000000000:ℚ),(30759/6250000:ℚ),(30759/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_29_valid : cap_relativeHlawka330Band2Box0190_29.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_29) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_30 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(1/16:ℚ),(5/64:ℚ)⟩,⟨(19995065722543/20000000000000:ℚ),(54743/20000000:ℚ),(42319/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_30_valid : cap_relativeHlawka330Band2Box0190_30.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_30) (p:=(109/32:ℚ)) (caps:=![⟨(1692645617/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_31 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(5/64:ℚ),(11/128:ℚ)⟩,⟨(4998475016531/5000000000000:ℚ),(273697/100000000:ℚ),(30487/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_31_valid : cap_relativeHlawka330Band2Box0190_31.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_31) (p:=(109/32:ℚ)) (caps:=![⟨(1692645617/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(2341854317/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(2341854317/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_32 : RectangleCap := ⟨⟨(5/64:ℚ),(3/32:ℚ),(11/128:ℚ),(3/32:ℚ)⟩,⟨(39985751652029/40000000000000:ℚ),(54737/20000000:ℚ),(303499/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_32_valid : cap_relativeHlawka330Band2Box0190_32.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_32) (p:=(109/32:ℚ)) (caps:=![⟨(1692645617/10000000000000:ℚ),(2341854317/10000000000000:ℚ)⟩,⟨(1692645617/10000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(2341854317/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1574878901/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_33 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(1/16:ℚ),(9/128:ℚ)⟩,⟨(1999281878991/2000000000000:ℚ),(8171/2000000:ℚ),(73389/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_33_valid : cap_relativeHlawka330Band2Box0190_33.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_33) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1182237113/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(1182237113/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_34 : RectangleCap := ⟨⟨(3/32:ℚ),(7/64:ℚ),(9/128:ℚ),(5/64:ℚ)⟩,⟨(7996874700469/8000000000000:ℚ),(204269/50000000:ℚ),(191739/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_34_valid : cap_relativeHlawka330Band2Box0190_34.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_34) (p:=(109/32:ℚ)) (caps:=![⟨(1574878901/5000000000000:ℚ),(1182237113/10000000000000:ℚ)⟩,⟨(1574878901/5000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(1182237113/10000000000000:ℚ)⟩,⟨(5324939311/10000000000000:ℚ),(1692645617/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_35 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9996003937051/10000000000000:ℚ),(356863/100000000:ℚ),(356863/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_35_valid : cap_relativeHlawka330Band2Box0190_35.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_35) (p:=(109/32:ℚ)) (caps:=![⟨(791528049/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(791528049/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_36 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978888441109/10000000000000:ℚ),(471489/25000000:ℚ),(98457/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_36_valid : cap_relativeHlawka330Band2Box0190_36.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_36) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_37 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9987804616109/10000000000000:ℚ),(586331/50000000:ℚ),(98457/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_37_valid : cap_relativeHlawka330Band2Box0190_37.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_37) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_38 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9987804612237/10000000000000:ℚ),(586331/50000000:ℚ),(37157/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_38_valid : cap_relativeHlawka330Band2Box0190_38.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_38) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_39 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9985808455801/10000000000000:ℚ),(1172597/100000000:ℚ),(5573/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_39_valid : cap_relativeHlawka330Band2Box0190_39.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_39) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_40 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245132008517/1250000000000:ℚ),(2599251/100000000:ℚ),(24571/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_40_valid : cap_relativeHlawka330Band2Box0190_40.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_40) (p:=(109/32:ℚ)) (caps:=![⟨(33393395641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_41 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995777689401/2000000000000:ℚ),(1040879/100000000:ℚ),(471489/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_41_valid : cap_relativeHlawka330Band2Box0190_41.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_41) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_42 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(520747/50000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_42_valid : cap_relativeHlawka330Band2Box0190_42.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_42) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0190_43 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(520747/50000000:ℚ),(520747/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0190_43_valid : cap_relativeHlawka330Band2Box0190_43.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0190_43) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0190 : ChartReplay 128 510 44 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n128 (by decide) (273/193:ℚ) 418325448611957730807144016477175546111436413945642868044334225808358334759608204583100877790402693993122778499094362446794224269277182875062949710646607017878125973853956707245885799159086454811802018921658068982819131064302371122512743619745694971126594691281872337952010449068305025155666091288783343342866173223261485730855756516079324068269697047566556993374401980891282451438949529758739816357195525718463101636358642006735475979030962665448951805707809717639067077984733973938714998945990070358063873299027888344180915402989406062430649426703646211166036227013706821565742839868532849650423746084804677718914608303376009452977574608329713398985873880394483525941465523148436740896261734137600799569853439637100867540429178260912864676904789663257809546804519388081205378990124839384995030746168321124028718941724633445690946776450250289899460539657306722181397924116793141421176468540409815824800002976002777949782463487714281059065372803521153437810783090209527339876512965051870686757816900146010303290050186251086713284233298798175894292894043050111363838111658274989209213413683099975961254924338593866743903141569836277224040970908323213292930606851109459672259886314563896790432467725860650035307784783264745229175354253952544568876611616741644613056068222686979072152825225262075522384759848868373736603665429668388679317737097560792431161045782953328175800696367395880811858069542459856935009153007556128907376543780770711104634978623931920826649586415476171717816855831805714593143094175724965112543585105704624305370290117336060923309498517920922709173492632926485681647404159142220033637968833454220732699339214381556889182675698674815179647744634094399697314685521858065601963624323728399520948898591395480774515050973401223820334170425008479043399409138958617600602375715749066069582601531403516659390787032129948882605681383881990746683340462925836162426525110107889790693211770223637948335223571294382090978960455858501337997260090697107125752741274217932678366562194819174655696386483995460638361551662016852392065857410427276069883182309465368825059182898952401416861920870139963234836965066221808629383993710852427171973654882370047916597175657281929812265538113787687576463004699069891790068100936564528374318998377513147789696651607145628865896795716704783282386567697989970625491853409173337953936865080249297933046695880900146309756560517793032684828116641633824357200503412716687946016138366490709638499387830112392191587779462239842090156547790863295983756594267217401870624813216482850690419080577532891102884265746983718462364488003933918391541372931697160606088613100754985993263321139641623796930041903968792449180333432106985437105086074709468858083240938010349394887495295714052210337500202802692737895125878444918798158936536634582232032441669987851174508782892703406818000426887470098727796193606731150012914486505686523566088491142953825998490634136146600700938519193524687832467997968113360776991955872703336461746677536058281150597912771482444576942107989732186807660618328488782359751695186911591569461797014824698950579679146539971121475926842369013344530874163446280188288502349130811064111361877614687879921508791746158859263197083603067669524116543810034767907240411998548236778125922473699454801608042820820274991885845632569651762190829773168787575843466795063310168766227204872033245526838710118600058022841424876049419501238489110384061342944194177103380444383514718112986258090642440251395047282915956133518742211379938889110178212298957897276137017116496242305590910300000944124609244003863826349280251007475921964583562558699132198931132269057016521807055515660603481314094158002554989869809072851819409119857781740584827541227628483339833372579234133062274215026268150376209294395961253163461719681402915474159932677579870754389936415403876979087259337759785782968540266053928180822130688670614994675416610896000211076760602409302937521710253122950694448735637561224213356879623098275919373935309859262054013925110194263024976141868133424717281330036217877956539829060417132605386488083464390487883774185889268785700176159448598610647185666875524525212867752627967733131918752803855502914878001012283491155662865134704814391042219690874694567854018202398555058225323896608633468591049431544189421262299847045349214064039796120492824622762130246480949236327244845841645559935432484086521930620943295883245351662130219236827181765514458760099689331310848711129119301562751151011470714844211941736432396915158490079788392829069361475707630265172713589546803017555691479848190238396211917249723209469583402370927555728685688075369662422420099027747024022657445775596932767355720109787009613442749006563162427433799660133010044859232175368473370830241782310992430427495337936045166873366319324718623534904586403711726844237622555689170356985813368371440200420285409194003509685730450453411642667727639917707613541502288594563098089762047292965272084450107999222194343939206122502778487781284497138069135328225221953985329795556033759361805793838532983562705867767103320179939335835550509843234858328358518035091080776040991528227251890042056485733477714045944240669855354758161211340948076950771917613153376756034605390415890042756615152537080818993980385017294534668937900408353098392725042548852030404770059531156716572289479474664051928685665499991281535558186824343822202175229425636904706789978201515464183888223517973482487853504248190952641434583767615174310016880695773692692966067824412069293306632724593962200320426456367363011952835051008410923392562103601812994161944189749734249445506641829081716718023252076705653240791508305938205198933605300354417231521488243501135961333610883646366067888069279702811900683076334503762382473744520183875729102203905142445387262334055721090868790820535615063037750222133361236777966225436652560443509266373246679602599903452517178928954038133496903029760435666054791345843173760299208824888054006269902934072546951322286713217119801324813581824700461297925100319470790531483088842577082057103030427141803810338895769487303439173969909227722137219877617871701587484431623531545802507545585534530791764811269965272453369422550814339935985861309563211697976712782906085487912257068856500591537546604778533219021739210664990110141125694605780382436456116020737285522067099889663002322001489908890873131262790584835218280622398468629906038547520721217595911181808229572865110088431827061617223328622042970811098463788158309781508354684086460269009145819733429914147523853353012966390676063838041578814356837676236184073394066956860603542714164890546107669331013106888376210668824448119696272178189838661646172211686764645573077120938531414569632182369036630840595726422352443864446915413299520584490668150647303287060943881668009056560370844860939255093553588017061931223405936703030136837021505573351678362312317682087877951793184136571471237676376644418167094525787475925308561208970027769551656381584796558366112286117759122701338274223629385166078710675226450218266644130093158662590260179490236726019471350132788149924617648666590163134229164476120255738641799467344286258076637999192806430306737394381977195273971489957089267349996593173755143549212835166856252962588490198948945245147205671458790706808230697353578764409080813105289441065945671556061415842279665353975300912682612619721613779012786032786751521162911090623276154097203153559214221748704565764565255137504334648568697106731596837560204201074486713249855218302426073661395649072425847907229141464168449680051203953397113501625136158312898958647477456043194658465488392694074047511217924296343193684445130041543551205138431172230572934989021337809390707275973102611573477532367473590882860248077419901121815965920046630030173518376786240020607991426896340245303830150555261665417842976391197944900816721661721888790655176827431722762871815585737955310002935251813634134197077043808196090635197894192408491739158541298650807233994972825581896870325095701387053685889296623777909118819615932480613367909809540118861010566445209759585074189526957261554398673577037734715345525937879613279433989259168922092978137729729789905914496696432379263031934196231970034348048296090781146741679451019228269340484209527570845211574612031309816304540264190521801409778031768809800203795653560479140451885183608556073264000343455964930899458979577959500987285722447826569042617452398040481506258391983401835335502583079014186442474753634029906119151129049184395112187977423735039127782448192735375527328433417788722371752338884166072889279682068326880775467747483255867349599748026448145419521992656235336421731456969078402547848934799263652992886434201507887791417138894981386906275663887275208818792611112493327849216762839597029881122966132670877803109292068262189640730816683366061418351785831972553102611805492988220808401594416483861542132674559091737048552178528699748309729317492955771482326867284580260447482773125193324955483248978346767514927564915948902747869550201207857061421178823875395674995446008095598073584886991921996839316788357591980697353665766309226259538251021863596952565684560763414912021189105015461216441701540987435752147470916488583678396307335988633956310653412997536220271369046915139314310457982629103799438107013111119082392583328703134036826572349578590483438062089785415070330661197276309226081052702351424339010718954740198242557534539642477777252792431010300571221819332825880228665758078754566441502375340714383078792758604325614400165907260092287775765160925648262645958500367630187725519059089656271022481410321999623083746141661357702750010295050131012336690719267714159834239104987615180237315617820006685146167904784785415810726284252817436945043759559174145573342536882351247251559414167963440317624541043321401072819726754396379715075810747517084659517957832939385083672017545935560137563209809432930961758658809276401712198876207041886769454999378534349510439733617399267883902899546905506687277091531988379207471243216807917695600504759334830691799298210137068321048072191712542740218717898149472465716102790678786403551483276045931280875038617667261127602622391317265242995668886419178419115353433715661047785445095185081234988192794867587684235943853639382919092271700799928354180167240955030190250202911116000875812320191616449204197229572413697823563852647657063746241424224988866467221154763957061609339284401102783094737320777707933810282553019822048636963259888107917113065057372768579643611914587343502709286139196268601876989282116637493571608563567600884547433053269460335897521397972469211062349888546617659155906188468595559495787754634804110699221856065279659363312897920420688671191570315095061209934835864928700122074064052450730059073638883382649056124257692820635457833816549030500415795479214053202340089394501593959355135376176446656909362993825026466309553801188612938193323374053190356072618063501195067774426046166497670572255864064358779965409996090167021341065490371108768406064552204856734119811404572904689491429796778309300074129456828401322445377420749699203533859159931630439565123883506794425582180149942514010938664529882735494495837328906570065435452678118572460280157052013437967159409383532778685895025379473265975559992516218048484702040134534495906746022888162884097311759023308990588338309312958065914405699846466872040399729875659198082634371265098306425859368180520537917771803442669867201783495152112347946436576872714678937590479231740198722825066129647018409795923414950661259397449924446914334200998695338616631002565928762831768728030715426143055695900590392340262953413836030851143547312773434891174608819995374556189921503390952260130790308179524957057218352659005678412893140636743889268264389228133651204264353638684880403621491540145319709719799588757144730485151309259016151653119696585797784661171360614912657091865533106061336696749297792869559733443381353341697661501547545151817354432787167799705129456834359498446739376226881528093775162937066172660935270499928840186153706751565036485226682937870128655731781491953674699113652579238875352987361958031465006908635611196890094169444019987529070665547061837607467719718423817160499126546616381766473006089878044702908093735830277360198279261975076856190443082907561715265697740009230809964095887675545189892418450698027509307475788873018631996545719297371303802450389404298932398187308742259142303803112041739250791513122595658910926396613681816543638078739683873251683642451621346741310177823626496820983723865624811299208327609843479405498069220382317249429441537395420016360200802706344530485065591092070685516946969885118189907507628484075492521408352189327060407924965154977106822692358553050136010899109933812529556667720122608090968406528883939628744253369321413984275925941011637989539513582736275465944798747272266185816930143227346985150141252326085113491688826393131784721743716541997499713052055903414345708080079926304106382701762358416798544270997749510696697962547396962383563413718605896209326546309504009907927551539034166411238100499195932242191650952013320679069000242493058793048128946440131310624460995242944222216442872287033010423522605167162776204764677848565544323646730475335196006568895290409659475951839546946585159418434259330174713287147835109529751535931713876149702571997 j.val
  caps := ![cap_relativeHlawka330Band2Box0190_0,cap_relativeHlawka330Band2Box0190_1,cap_relativeHlawka330Band2Box0190_2,cap_relativeHlawka330Band2Box0190_3,cap_relativeHlawka330Band2Box0190_4,cap_relativeHlawka330Band2Box0190_5,cap_relativeHlawka330Band2Box0190_6,cap_relativeHlawka330Band2Box0190_7,cap_relativeHlawka330Band2Box0190_8,cap_relativeHlawka330Band2Box0190_9,cap_relativeHlawka330Band2Box0190_10,cap_relativeHlawka330Band2Box0190_11,cap_relativeHlawka330Band2Box0190_12,cap_relativeHlawka330Band2Box0190_13,cap_relativeHlawka330Band2Box0190_14,cap_relativeHlawka330Band2Box0190_15,cap_relativeHlawka330Band2Box0190_16,cap_relativeHlawka330Band2Box0190_17,cap_relativeHlawka330Band2Box0190_18,cap_relativeHlawka330Band2Box0190_19,cap_relativeHlawka330Band2Box0190_20,cap_relativeHlawka330Band2Box0190_21,cap_relativeHlawka330Band2Box0190_22,cap_relativeHlawka330Band2Box0190_23,cap_relativeHlawka330Band2Box0190_24,cap_relativeHlawka330Band2Box0190_25,cap_relativeHlawka330Band2Box0190_26,cap_relativeHlawka330Band2Box0190_27,cap_relativeHlawka330Band2Box0190_28,cap_relativeHlawka330Band2Box0190_29,cap_relativeHlawka330Band2Box0190_30,cap_relativeHlawka330Band2Box0190_31,cap_relativeHlawka330Band2Box0190_32,cap_relativeHlawka330Band2Box0190_33,cap_relativeHlawka330Band2Box0190_34,cap_relativeHlawka330Band2Box0190_35,cap_relativeHlawka330Band2Box0190_36,cap_relativeHlawka330Band2Box0190_37,cap_relativeHlawka330Band2Box0190_38,cap_relativeHlawka330Band2Box0190_39,cap_relativeHlawka330Band2Box0190_40,cap_relativeHlawka330Band2Box0190_41,cap_relativeHlawka330Band2Box0190_42,cap_relativeHlawka330Band2Box0190_43]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0190_0 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845268107373588258385470747308150573483344710363572731976212832528137254957750252597831846598230358906511805078137995380875950050873002851554340201869095291157552495784376242468650743358560611104367004200959893415178103233387867012077822774423808 (-4103332939770791587777857/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_1 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844760374540227788958534530777213102740080130567960797159320648650517903977154354888930465852576541577302462038646146348891721936110584837085664102426126869308019543098732818996318821162036908949024000404400392544689757898299145189203661168652544 (-2051395567553601293642619/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_2 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845064706886453768930201745292898662503784765626598310656159759714127706277956686237366102171148649979172439963568067107710620644691882636294268818078870428516875640568545257852083502415117229327782732971396048408649610312617126604541354662772865 (-164124634887498282016143/37060000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_3 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845394070333733562084439789636993710460421935074223486363557382248924811113909217857841973942134637863149166095241517441876168303179638101790079937871153146001355943788296308141573839775358984874377057703276490086585403995441008269614300568047747 (-2051733695172319917790239/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_4 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843689845660574583910887672469304813923802758216334528652051721526855567004831195839924244461836349706161677601870431407110873724262286767890264311357169729580121777779298068093997308289144097147053646697765848187002263368063044409898034661241092 (-4101648754634541126642579/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_5 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843230247556401339299552787179699797541613530308112534334255419587784654076252149945360634832994013409953236002053673528907609343128632457505607166496010260279133053216006126824095956910151468734684516850732873853971862656477787598858998902501636 (-205057916129019992769657/46325000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_6 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845364767535933404598636540840758796431610840874754656331663859676734776638962819158925345810329532221262139435613076206250247267649009712300324698171254384168575206461429462068443400572055830853585197028829885489359849299641033281504564189409543 (-4103436050028809524218117/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_7 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845283344828444643993347708278581460920370636313756147154423808936899635698509776320551443258248609204510147194446721522254178944620744783863369898293824469802608132725354435854134594825250407928745794975402622796828341593733466340544791366676743 (-128229662803013357845917/28953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_8 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844855758402935998358171814568912887769254036495796406345211518419903851821089463903334102608312181517465050585671323687617991668060051023126758015089113671447900048117436252031686151706941445961453416949823642468124090446223490240650606910714119 (-4102892885449598133220149/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_9 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844677362969924761877824582220687508196123033728320484911214748567054026507236777041806489385247179647208552873028534050544242957902678424646598389839347713028090090594094691987737931874674206948998825287732075159495646760056557383859622673985799 (-8205405121839209850742197/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_10 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845297592499907833824219028477088039589402503697577163305715384777092313772290174618153017263503956142145886313681986785854753994582584851015459254440222554410194223039032738938378797985230078827294315679019494185067782853656379387208690475303041 (-2051682172628663451795399/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_11 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845388522337349983738911695468292555392556336439774338582066784337287108225432082636338150064865050339181535587935234254276276425120810998771221228637808433559600822878713809296815228200241941640915803362697895888010781879745798867207478194286861 (-8206922888649270103386399/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_12 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845382792012447240728620046855390532864669726830195407839476099526586133842467579099449361115813970832969168520052489520604087014080136036034353970858383045648419300055666241541834937497793975446125118002491193878714238701654389046703362438672653 (-820691061804252284397429/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_13 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845381515712809236502484271514839360653157655655385651115482979426549923639664788040479861499097980024821223570092481705445890901540441171500035992150227610080681232010542689845772126581133043143386311916814849765920110697074334075589157958005005 (-8206907920198688290709049/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_14 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845379484052161854152625826982830126023738696033530734280531402421050525546846166331756976652137287805999048484287199445086972415803816334398426329478507285484837971761441735373588576531431169960933582161238175493546689230648744084122820863144205 (-8206903600209221081331699/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_15 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845242320911523605818294522890108178119991373620622224188292897018966406443523684130212867199160811070408575017020954726611370119288679342589236576524541658594865372759549635634433863866856372499592367004202288635705438723580486320635638206673024 (-4103305412059515346663647/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_16 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845375577012455504880996550417802689521650530334302828302447952855054066317049610989078688749907247816474683705127474556724290524062919081804160655172930857490886132549588192590649572734185445275268796251685764042075547492709558580345391105859712 (-4103447651600744283583413/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_17 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845391283312076886658376624202168836624173874499290660146265153941124995109164360640066072008930396460715954392454084541462062161343313194771830393570042600652069571397599126813826379123106492785548985204299907660911742538468045839526832638935170 (-4103464447018129702638297/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_18 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844384699648956589740935566256283404078029445523491316143381899284217794626517966294538140002317686588666581194951335777820804722051420021733964834442703825053848114008519496487855159109416220504614980893969548467628988702939104529192062934659346 (-410239019260696045957617/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_19 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845373675586464517298434530414417016369408392728465549956680253789910467436309293579077617093404191787416870970917255325654484877303910629757201064983041735026667371804477267322576344681544563119188698483227263683874478987265948176578377732141319 (-512930698089874023796041/115812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_20 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845337991290476314402333974198528595397200830869500770186939525358323345745911666673253692280492737129214937661218138216001729383122568695614326743262172840650538149064452517710996514745612507538603325889310841936184285094420958236479641025851655 (-4103407502402918176269897/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_21 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845234741254491795567723824607535667274477021893426124753499112701641510763801967357630812306555994502031872149382772210493908169508073312824799582493842405490610565297731637405624616276580788258832106206763654468578918485745965472319704314753287 (-4103297335631651810795913/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_22 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845376801218229741011306815488192772187741233473850898737458990825307426227280758951850546439202135566231136910051754559939135036768877343772520033724879436503165868611942739831519343831125829028675240786397021222863422776446343689241722799165571 (-328275911136819388797249/74120000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_23 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845257610460242364057700769931657663725309588918374716650220566625156425737817090892854162454987531224913134553245624734705379106581616952625807334194769415573159251944700520174585782693236536537125694955621882990493594898674175730092166810316929 (-1025830427154674509207329/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_24 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845394591272361386466657567404619291886933265546898604582171153645609151086874668060677062868330096445998099430288748733374741039244599318869825683214318826239727488517788936124285815240745247696310583940402420786963987706941749044273170504036631 (-1641387147348608920769703/370600000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_25 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845390085153232701249309404010265229410538670157159475649967267704781551109970354352574528282289022533954530999846818476035671937465328491028945761955702344565904176916931151134791924005725271248264785292342354826947826220427875124064171657605400 (-4103463087207143212444023/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_26 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845391153077419994473693987689435790498422071661623848712896564064863414976067257112645894730283492178441470716330037706743852377418119000400486809681527382574309030364435230882054229310133424105198422891813751802626098059643105649831295660667160 (-4103464219944791382108639/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_27 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845386751146016871421562434229421381447315744170308042927125858889715417532393348120934723304772508595666452924190289362291835252025291561883888049720143426574908574385011167893621321502361483616139963301430266044587260189795918707898559436239128 (-1025864875480962445004991/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_28 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845150479431482557302227228953148027866056723012074109911982678555983304396340141351523331222085104919422748341935771658397434884934643828428828433421541592109895076374130667934696959481013700885916322628767804174151937624467737743838783420051719 (-8206414724964022048830819/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_29 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845364845676726997460471188763373994401165431520420326372651622012910689400014607467965411228852012289655257343815177926341958090538231654604626294053964057187693076948313324703072909706233804695059781156416204675081381655455160963509919804522626 (-4103436099275640977577927/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_30 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844539053764305808531668672633743391450753951069718510063339627344334165873962173407065271013634782588345295249794477219841870718253906422756385535725998092037201386735148612661468340210140551229362070544376005421624935707400788701362893804613906 (-4102554916547828051688297/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_31 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843618659397117109275149150392092320998804591807395429642947791076562374243623292083159358806255444388992712165989488245799603130557283815938301883280317718867965472562911722545446687415531600599293289122632058343848812438207539829648634608410752 (-128174149511435065791309/28953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_32 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845302723745390201074134683148549652067065311490469090397353873428260173606545111893430941561362774469496772950728578009356528617696769153326406434604727276068684724102917505650527223687670250691017379916483011958670852819538985633417990165545088 (-4103369835889991120631039/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_33 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845295248276083822273081083766215290431914501809599103001729891900136074223632625053665126927400326253174612665070377695340445703276552352689928054903138321244198895981658621408890454370387073550305081405358885906498235985010239813530781338710144 (-4103361857912377215140427/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_34 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845343903943898919672417386194781897561322721609692728139649977873440508984147475210548377153746477949457614986461429555694607140023066872244776303206108263162921890295782286343190873983626721168619591887704535013364217062635074836616271776829568 (-4103413815856493823935193/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_35 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845278630333864312799240063534573608971929389033834943122145204165516425840927799905653769181514812928086974316629042629260129241628993986215514093744166448934109765941988834102493662369038218896018130555733204936508875312163557479582443642478720 (-4103344126216147860718911/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_36 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844171739938006359920265057536500913937235095676305737582745871667219863216348407502397268588324932525110291225752679613541052603049608958719076799594594299383144830687224800895852525261279695551056187960190035294251660818753725637929552917471360 (-1025540752281996649024029/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_37 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844183304775538851505932555317766415064191506786548369477469170441866647236592999005136741557795887088052440045445267751452065323540189512623496627708672165270953790184206392626829535738108867355997544496220257445249044223200110717410364189651204 (-410217547533115536202617/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_38 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845380994774182055942801258093672778867695803965882283881198061908447295791954431103237310249612421457203798681378706643436066294910554679821830769402338247097854134627593776945573792680319236956688723520057574664613249813181082368828851331346695 (-4103453421719252739355617/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_39 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845325150153307035121427882359257758068639070230111733682738685084549459221563287627286443819488797488092298800423167235783332526731427252295264303621433593551043016025590973727625042692156087853736565891241916961915779806760767522680043819839751 (-4103393752393000089219897/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_40 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845063795243855135920089996315679354811028371425537980149692762385316779503567803508540501791750854139301833270798908691423154892304933764414718721165434826012599490982322130756180224882412136561746337298784863483542900838422288308981934274195719 (-4103114908301542091195913/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_41 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845304807499900200557930421431638881797368476038722614536399138751145694764671149804802852958381558747752796636508421468320356787437967748967513446285983084628263776098898620472848447743809300781260471514248198942887178825376877289633329130913921 (-4103372074786484243649789/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_42 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845348670532340987953633936175328145310487730172669969381671063811326208778572054866287096212363908031341806168862563240383106672490930383079525922216021862401258849458302082514095295328666107874583191946377672097356320925091960374406984577335427 (-1025854729152965118944829/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_43 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845392351236262990809314970999903563785972896545673730453494962497502939998414482294369824967644905132639407429392811282648007523382917876337948245461636710893837099007570963709538109483612604071729401817007007016567908467925934148687114772754719 (-8206931113937938233587271/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_44 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845390710279586010663674231609576023763709305573265972288436270904976481441188672882599891826528724947896497895062511689277754547850962598579312309253664066463878012080637021485493014082557199088146757822696950280732993431199891334130002335985794 (-16413855240279247415670981/3706000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_45 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845392663799439925090173430233392768254618135758600376010806684947839776085575583951560506871408956860031633351373358993593399208504087618525040974183539628410496235823777718886097746968084370875270772928618901985676280369024491974881818738241805 (-4103465786393685833344023/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_46 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845391960532292515720229666554980951341970892067414908948634474291031548689685544651533949732095853006743606075532210601114350018357468183527339068160232317434604073334809447894488746142253108430475597815109881222159997947520676272791222863343885 (-8206930179756830471900397/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_47 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845388053492585915758148886635625179706310861733089135160278426441876733998981794316032841111560653755828819224399020394506010497354211844518650737067226205195750090593235058701902458331287755818092526450041919095889315135010246557999646750093581 (-8206921878076994084416881/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_48 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845184262301480484638889940003965465995286752431753895162992775300243308770930576971000243847085320562755444780383536513158503777944932729376916018218458799181032572473325299497363143631621676944530110190184796929226741614566947084194370504438023 (-8206486941706622323530819/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_49 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845318794702050319565625915459094203317969480643029946513649302350705033153677245033204983990621911254753490885568494187087767049049111670861311946614077243462374130919193480073438920928359938125413012852188166785864108800739919682827464602644608 (-2051693518164357580906929/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_50 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845245186073974958423424830354664832140173023806525782758158645387937474633546986954540704907919775268150585157228852409483461256960193005963952482876276516482998011745758512774318859097280091879759319380678271334640033355905664638735486792474752 (-4103308459181283941015427/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_51 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845383990171290377575151729358307122605007357599122560971401644781591507594407827070297426134141932618794249265727134259472697021893377839353820231041856366093289796022654059148531479735167410997421932689375061722641401902225359244294361652904064 (-2051728324747275070976187/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_52 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844520820912340598725714459583281336128992972917223962602998593858789234558166990947300621116959140035349034200675719408015303273708107052431659920366434660355852089285737344605349271367592876200030425160986172328736382996758276841902048543584516 (-2051267773641467597001183/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_53 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843607667592075449638835090057601599942924662250683044914047981071594047263881173097474506763020679558914738378574395072018894233899201494819144769751723632625495392470331974460932046554667585090226549693042991185983254953276472376351575450902658 (-4101560988933373561762101/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_54 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845272769774304544384940631781688786802603968205968519835029251726415730577378711372672133107384946672422547150626494012488691030684240145880955133413396000752674819270416045943658829628359941269594534183972222914475436482095235431774146428104834 (-1025834483599100149098777/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_55 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845376879359023822591155059062403324376119777975087806783010711638928776935334581104276333636872205488817322854847886385790575091969745301682444749617310455709667865491271002408719096790537695600584484373324672705947477767695545111131855465644162 (-2051724543177064162595319/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_56 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844064218205276413925177158580128855481430324581909175158061362374655389693670001711154645594240699396082762088295328256018609668496451125323319953374501573635541400851077070445872415232078995316196394377138218359513699512873643607699400661069954 (-1025512069258914107411529/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_57 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845388652572007372704115904020066325747770816990275529966730446797470665941122446077513657285268173370337779602797586796301484176128593396743394254669365124884454579588886100251932235080869360831405580633527766335802794875775137404824638645416199 (-2051730784637172631562289/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_58 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845319107265227173978955202876510141553578700692516149253148331100563106442155498993625432023603246124113757859627000155383496625489501567725792370421714440158733490404021875306917763800677919560090096691777601253034179070012221956304058192834823 (-4103387370406129444487289/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_59 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845308922915057493071469559301126735396034250704090411543439800374164237301598220551645144075556031499760130353958052073660396867628561048297804264923231695228180953802028013969018953470867088102639919989243046996635863436053836809475852202016897 (-4103376496292928260990427/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_60 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845348670532341075737571957731419314888303591222139042292213404077943388208677048204761647042767222231270700318042871811417582959758382969698372821279106644173022663885034470368692751937559269659284201012702719047128915015824755895528864151224451 (-8206837865467607921737629/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_61 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845394304756116492893955679400160238601735670775404225897129057700596565104082650180600576728743293122374918833859370312093036418840823898014434404921356531500855038749476045844174623434838692359305796459589048549400777921318855554884954462433567 (-4103467575219264772363401/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_62 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845394070333733937874694081120827126680682564608283847240503503477596892861495441336709799018058138088590180464074001603604588390791614309616528616191977607981398854848540382430983355876732543241092464325431348845826504354230240639592748133040258 (-16413869230231903670201463/3706000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_63 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845298321813986583400868205573309730393548968637963758216618928936621759360723238233342830814823581483213316209771188752893692554390011915591060076331179869438972600443857416127585490059791087301456776782575662129053010127492494125703677011112215 (-16413460602744596230202829/3706000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_64 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845394330803047694648335047967191733063464414139647869968539034192743543227270080417201431798514225856423270466323113332839572500923379780931195951233855501587536440916603138883916777243487182719675793702920257918190501049840435697141468426481933 (-328277406288064820263851/74120000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_65 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845393158691135387832648111505087873799435082468462350650697107871603591305043979939816676632761362159329370602997686835799054590627452157061939475369376250257558198432395464889659354370127742864445259935230771361917950010446839214657947806019853 (-328277310767944930003851/74120000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_66 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845389720496193792342360035210365294978965988359701197014401075332573319622578418009353071644537309182862328710614977744287920133716586630376114266560710043696384127028797935233953024523506269059938981213874746785143244143401671841470210835820813 (-8206925352394817237648157/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_67 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845010737644637629776648038476752664747198166815269056095164583133018151892931102161037301561807846816749715652850401905177198069874709223206263160839138262896065198493457961686113497380445000802139406350168541259306656812684962305304625905742087 (-8206116685162552561282347/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_68 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844945698456985617800896740312100359640392605383650875718975531083213177463955089896089404897363389053800876942141702373713987230218129694109773763829817404176023003014713684897512630316753590596614613374218237426700495645588965888814750794330375 (-8205977824763067661057347/1853000000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_69 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845391127030488448377962591560485525935937142781887902113917348742786132776211426238410650748657196225714280342987427663327795337166847174949933428602979062633665966539210744141991944227264824385129705686888339681653116186461655119708741143711874 (-4103464285385939291610957/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_70 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843535283169774396441282493253023456430936923112893493511323247490730223654187430165374985539192653132836085001408504224018940916506230710750483730572268390665155610800608898449123105692484779944141514737750108651996039434806775377323207661940865 (-4101483813011391860085957/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_71 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843465347159023029933517995854618912028109901793515973611422000395644386529413065512102314272418553059177638103843107615036658617369113255635410653641921237041405627362588459876919330823113826034172830353443299308533050982107419996341543665217810 (-2050704566767126411520319/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_72 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845379536146024882998294639067775673886332172515672705281091229033608558229215157920404123847344666122685856745219975890992458286040964028143731223670949723693556199922564110402074175043493576164875267595754294366405609871209972014734214149750912 (-4103451834461972860809177/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_73 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845286913258042851322089163546875024319362716988944908623365189824659770718600671598883078893172677760574476296970884924180827019033435243593539181603893699765671188210858476111156386162258813540833702916625773252682929203013815734139341790580864 (-1025838255464425421898777/231625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_74 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845375733294043775680380275289056596853391092154778206167009380833628318686756085253523820805064216199219257067277678549774096507723033969744751339343416618319883687509930824903616780196043219794447793395891311592523961427766176040792768661225600 (-2051723869542445803357819/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_75 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845295769214711841851924321152479212583730694027106384580546644119486659049306431197374075017817452474544022677928854772464515211550569794248762598815386084304267306870792169813609372810946507907166382169327797192751322281286229811211750914293888 (-164134497821124878065287/37060000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_76 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843137260011381067692690609104339185380995383530863457832988548109114578208528270687888036551880973350738954097545907287999305408079259758294335750181526803487694426595345105733695529542334034191909779146841706810073892655411762205870698675593344 (-4101059080455201699679707/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_77 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843648847790584803933166325967395685430191141401593322494715368022156881853499039150555768248892269091737878852301512872602787033573688981365300893493301910778910922678132800597828457289220906433099116177183913638721738590652560487394867864744220 (-4101604956153894940542207/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_78 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845082575081379173164341026978487591484976835515770252456295249703334906095704851901513069127939263595504071977399993270554766768831831635855134268329521223709349510104891093932268288540902488331985752704946740146494543844496231327178294742417537 (-4103134969484541915209709/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_79 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843203497357875818400179881506702752172785993272633484224575246297605650832493248952732154288539427786616118250985714761633702133934493505595917674911148411949201280789939111260504460210103885647882906444198918759064409847807178211640245408837890 (-256320608441107090802973/57906250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_80 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845194863402551600881893275203359539524112363535785029561752882867193988239929814537596452870436404265019064654797977233701861755807474137230655691630200551245878526301766578755863785795147204197544821937943274276585022446695413852333780575170691 (-4103254760499527207360427/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_81 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845264981741822271751420845188963716839538608644307500479344460187254878790586327341914509439125138669532795534428803984296840937675994135343040089995451812351914168697934959455239205274563712190874890734584986231135609175548402194054207146635555 (-4103329585775834823578703/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_82 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845267768763479831540818446675518323253389560216496131634594895736272774276964824072338076213053043787290919747805325276561402291678927651208524954629371878537198103643538173789628787097159308684311960972831225574406151188961143817336701473075491 (-2051666292557999295894933/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_83 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845268992969254757198894747861806055407958040637453335635191832757039512784144804305130888603406881201529383915197681370875618207351046451536319772614839422736346280461511962262492418040599294353229718890271441124980214831243731252508034599825699 (-4103333856322203184331841/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_84 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845265138023410491801324720483684232933086387594851295373360854241261792821341520323337595731216919255352798417941499308440239088007321495245534067763967533824338699208298203335990927801981402615862007950124157988749940850454018392748309969973539 (-4103329763624007101835957/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_85 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3842217100066574200158195282285881708790827191997179053532683386882042341510510858494606124870067960028042399600061088587086096735229818669891416998763999904743331553027013077813435466290848418801864187044699585377384551507377350028644606261084288 (-205003857544478872592457/46325000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_86 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845119718005524928090061895099792950627683830977678990704153893297122152933676621270638495472362363600361600120354912116066491238170779000983624246741722368521699938821038967342324158777994165715940553365006060773590357271621461195756166673989761 (-4103174536040607271109709/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_87 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843866417808388639023360289557490792924101165666758339594985168524791136156294396631596854916567597127143133747783298177444839743868383191521477197189767978072789804861475544996546577878391036189314013140375938143356313141783720675525329078108288 (-16022801418644185995303/3619140625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_88 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845125969269055962959158891601409259623593751449780533031508275315798616593641511427582828876248357072247124815060362303332820915927930400214477125263994431006949320181186377057520352181353084379483003069493862470137915605479036841763165806166147 (-4103181227481671937260427/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_89 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845261439359155064758393672224587617476823570120879484281679268519160979299001432818120264121119474364012833166568598235249149695622134974899671146129085056888505559143576424045364814490308347704327882674477683807683701223993906202065695123779875 (-16413303127831930601343/3706000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_90 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845269071110049087454987183695692464485220330837661328951024810595127649662312522933140822062415259171723036870516508845737127685118495581315057326567891755318943240284087768594346981678229469287839842509878558823828587173230832160280093253251363 (-4103333941584111510813297/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_91 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845260397481900184598707542275400784375694904521470829737443678483557913966491000834775079820617551984056744918944331927479253375655952375134878815541640374001109613078684907192735611295577633190576337953292058125288815001483271085702630528069923 (-4103324700786060761231841/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_92 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845261647734606406025209018689215920858429093574782081376230174261316120589746896160775866494465268699748075675222571075781952525296593037353331679839806240970860210929446371448725470706235926717768396901797960105072043481073019684636760866631971 (-4103326002804785614335957/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_93 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843055681022303794554603841818356958331007708876907742877417566080546284136274261918831265787532703757667941117028619319679949318984286635006289339881479907283341243453574197237449506107367926422401207399807230247804708240322459252119743123890304 (-2050486007101202784884331/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_94 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845125786940535755993204315023337949435557403870906336361513361243708300267773186265828713671588275994779648950941800433516668144027009779956679411438514485842420051318889261910364088156153221557205081537232764732365345636061488553342002862010497 (-4103181106309994866041561/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_95 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845076141489328993987429486643875158599600764536208020795667898660137006805893269680137760282549651791507447742910621073115211184710061173775213222327572550392543480520459309112271147428069348440530320258503302972326475815108608476088183999053955 (-205156403276206360228971/46325000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_96 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845299546019761234500952005917865049189279311225531414195667552624048437678129071054620802314145459979553146631628061640262220839513563947762751353253589422602186256527467264034038622384214418610150774493838342715910922952669499583318579141751075 (-102584162957305153853151/23162500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_97 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845296472481859376209365303701639755751312835843143875202056964189185963604938233867960850408359617011902394056280580080159790911495511942804486397548111143693705554729552870292598879826878322900571223004880373687652152887835414129833926386856227 (-4103363194162597306658859/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_98 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3842908307484564136470072568125989648903977663017069542938952257304613807543594527567180608053011630783540991933911178481347962731086008075378895050518762969904138329279730666925746410976036900673148132079403784769562911510223658711708817494454530 (-4100814737256501074318133/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_99 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843562059415231258563982290850600968364874486924809934194864834081085955660799595464067087260231292553708654737381698495194790147282164579318809776179504452239929383110458798198910327831591823009981794597383775552619851723640018821117113625555202 (-4101512406648328703243133/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_100 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844729456832681496174225591629603234679184824834048954633518308592116546341937181847661483463843261899869996689455428272189983844523794455944747653843188050976002799134892719282825395676809472348639120454775540876407377188113440286662251499597952 (-4102758165868142485442619/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_101 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844401760389009625192318057929663402775537228094589713314083704399547540391571198743743220477955943972170591803928779677602101280781585453824068577544878508995001329232530468387568723374688191805647820771194397813208607551816986907883884559196288 (-4102408477988386993341561/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_102 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844144416706990535255232022949831894083332552631534167671865063467863471181827658558208082300963298218006388352680409009008272452242414069641046360889402341266823095675687321108871266635563226776565045591801245185650538327328180225572320479477888 (-4102133813327833403691561/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_103 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844127199685349544227473879527244770797468882902487808436761262315171718995420932443131922166101975704866572365468170738105296782436175408320352838058269398570587787144982808544277226478837533327096896110733643622141663997164882388322321871908992 (-4102115396480456589823413/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_104 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844024392447198922465999226212907828702914663897600136223519873266557633454427830961257467356113150304843352692650220356198667863744107058171531392914151683609926670843783563611988965813019078204569685623410839154116231797095953002328175320400002 (-4102005709361298453291333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_105 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3843734333819368280097221742542840021906581154593556744510250021097977323577303763115125082816010995563523056442891058461152005107557231923122309520974172865832456362840005276624935948635384763255477043092762856096561449139356358904661906863669378 (-820339246117395473804637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_106 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845302645604595362929802123999833316929015517648427598483615630768223461758788835348939061972646935616692354710722933383472717787416658345888339466640674042787961884634307486570294672810920998773694143467197226700996869143762036571514022720499842 (-2051684889032143508015283/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_107 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3844236127952374304312715907315054992640266317656949795647906572211547455827749564222766789492698763724075854235827102133362970351225681867077992809202908962007844170888305318398579188410651394682619981795364523877348935105128858526903686061175083 (-4102231695952031232141333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_108 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3845133001940528066607462174024369908418995564358937893873030849415004844449032944139389140028793081113971364918814021625254903959426599739894498179171517819188693403492612650099237975588613674153906248299457906523353076208955540437718480517411114 (-4103188762415289224691333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0190_109 : ReplayLeaf 510 44 := (decodeReplayLeaf 16 3841831918045350418747521284850780008198965199708668645904017879672268164480119439462280471985870991379330182203647373765453592233405088370389803369863711827853022722725003813171120624365182182267661280705690095168122102525011320057029715743539330 (-4099666115837631064654809/926500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0190 : ChartTree 510 44 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band2Box0190_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0190_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band2Box0190_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0190_3)
                      (.split 1 true
                        (.split 2 true
                          (.split 0 true
                            (.split 1 true
                              (.leaf leaf_relativeHlawka330Band2Box0190_4)
                              (.split 2 true
                                (.leaf leaf_relativeHlawka330Band2Box0190_5)
                                (.split 0 false
                                  (.split 1 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_6)
                                    (.split 2 false
                                      (.leaf leaf_relativeHlawka330Band2Box0190_7)
                                      (.split 1 true
                                        (.leaf leaf_relativeHlawka330Band2Box0190_8)
                                        (.split 2 true
                                          (.leaf leaf_relativeHlawka330Band2Box0190_9)
                                          (.split 0 false
                                            (.leaf leaf_relativeHlawka330Band2Box0190_10)
                                            (.split 1 false
                                              (.split 2 false
                                                (.leaf leaf_relativeHlawka330Band2Box0190_11)
                                                (.leaf leaf_relativeHlawka330Band2Box0190_12))
                                              (.split 2 false
                                                (.leaf leaf_relativeHlawka330Band2Box0190_13)
                                                (.leaf leaf_relativeHlawka330Band2Box0190_14))))))))
                                  (.split 1 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_15)
                                    (.leaf leaf_relativeHlawka330Band2Box0190_16)))))
                            (.leaf leaf_relativeHlawka330Band2Box0190_17))
                          (.split 0 false
                            (.split 2 true
                              (.split 1 true
                                (.leaf leaf_relativeHlawka330Band2Box0190_18)
                                (.split 0 true
                                  (.split 2 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_19)
                                    (.split 1 false
                                      (.leaf leaf_relativeHlawka330Band2Box0190_20)
                                      (.split 2 true
                                        (.split 1 true
                                          (.leaf leaf_relativeHlawka330Band2Box0190_21)
                                          (.split 0 true
                                            (.leaf leaf_relativeHlawka330Band2Box0190_22)
                                            (.split 2 false
                                              (.split 1 false
                                                (.split 0 false
                                                  (.leaf leaf_relativeHlawka330Band2Box0190_23)
                                                  (.leaf leaf_relativeHlawka330Band2Box0190_24))
                                                (.leaf leaf_relativeHlawka330Band2Box0190_25))
                                              (.split 1 false
                                                (.leaf leaf_relativeHlawka330Band2Box0190_26)
                                                (.leaf leaf_relativeHlawka330Band2Box0190_27)))))
                                        (.leaf leaf_relativeHlawka330Band2Box0190_28))))
                                  (.leaf leaf_relativeHlawka330Band2Box0190_29)))
                              (.leaf leaf_relativeHlawka330Band2Box0190_30))
                            (.split 2 true
                              (.split 1 true
                                (.leaf leaf_relativeHlawka330Band2Box0190_31)
                                (.split 2 false
                                  (.leaf leaf_relativeHlawka330Band2Box0190_32)
                                  (.split 1 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_33)
                                    (.split 0 true
                                      (.leaf leaf_relativeHlawka330Band2Box0190_34)
                                      (.leaf leaf_relativeHlawka330Band2Box0190_35)))))
                              (.leaf leaf_relativeHlawka330Band2Box0190_36))))
                        (.split 2 true
                          (.split 0 true
                            (.split 1 true
                              (.split 2 true
                                (.leaf leaf_relativeHlawka330Band2Box0190_37)
                                (.split 0 false
                                  (.split 1 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_38)
                                    (.split 2 false
                                      (.leaf leaf_relativeHlawka330Band2Box0190_39)
                                      (.split 1 true
                                        (.split 2 true
                                          (.leaf leaf_relativeHlawka330Band2Box0190_40)
                                          (.split 0 false
                                            (.leaf leaf_relativeHlawka330Band2Box0190_41)
                                            (.split 1 false
                                              (.split 2 false
                                                (.split 0 true
                                                  (.leaf leaf_relativeHlawka330Band2Box0190_42)
                                                  (.split 0 true
                                                    (.leaf leaf_relativeHlawka330Band2Box0190_43)
                                                    (.leaf leaf_relativeHlawka330Band2Box0190_44)))
                                                (.leaf leaf_relativeHlawka330Band2Box0190_45))
                                              (.split 2 false
                                                (.leaf leaf_relativeHlawka330Band2Box0190_46)
                                                (.leaf leaf_relativeHlawka330Band2Box0190_47)))))
                                        (.leaf leaf_relativeHlawka330Band2Box0190_48))))
                                  (.split 1 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_49)
                                    (.split 2 false
                                      (.leaf leaf_relativeHlawka330Band2Box0190_50)
                                      (.leaf leaf_relativeHlawka330Band2Box0190_51)))))
                              (.leaf leaf_relativeHlawka330Band2Box0190_52))
                            (.split 1 true
                              (.split 2 true
                                (.leaf leaf_relativeHlawka330Band2Box0190_53)
                                (.split 1 false
                                  (.leaf leaf_relativeHlawka330Band2Box0190_54)
                                  (.leaf leaf_relativeHlawka330Band2Box0190_55)))
                              (.leaf leaf_relativeHlawka330Band2Box0190_56)))
                          (.split 0 false
                            (.split 2 true
                              (.split 1 true
                                (.split 0 true
                                  (.split 1 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_57)
                                    (.split 2 false
                                      (.leaf leaf_relativeHlawka330Band2Box0190_58)
                                      (.split 2 true
                                        (.split 1 true
                                          (.split 0 false
                                            (.leaf leaf_relativeHlawka330Band2Box0190_59)
                                            (.split 1 false
                                              (.split 2 false
                                                (.split 0 true
                                                  (.leaf leaf_relativeHlawka330Band2Box0190_60)
                                                  (.split 2 true
                                                    (.split 0 true
                                                      (.leaf leaf_relativeHlawka330Band2Box0190_61)
                                                      (.leaf leaf_relativeHlawka330Band2Box0190_62))
                                                    (.leaf leaf_relativeHlawka330Band2Box0190_63)))
                                                (.leaf leaf_relativeHlawka330Band2Box0190_64))
                                              (.split 2 false
                                                (.leaf leaf_relativeHlawka330Band2Box0190_65)
                                                (.leaf leaf_relativeHlawka330Band2Box0190_66))))
                                          (.leaf leaf_relativeHlawka330Band2Box0190_67))
                                        (.leaf leaf_relativeHlawka330Band2Box0190_68))))
                                  (.leaf leaf_relativeHlawka330Band2Box0190_69))
                                (.leaf leaf_relativeHlawka330Band2Box0190_70))
                              (.leaf leaf_relativeHlawka330Band2Box0190_71))
                            (.split 1 true
                              (.split 2 true
                                (.split 1 false
                                  (.leaf leaf_relativeHlawka330Band2Box0190_72)
                                  (.split 2 false
                                    (.leaf leaf_relativeHlawka330Band2Box0190_73)
                                    (.split 0 true
                                      (.leaf leaf_relativeHlawka330Band2Box0190_74)
                                      (.leaf leaf_relativeHlawka330Band2Box0190_75))))
                                (.leaf leaf_relativeHlawka330Band2Box0190_76))
                              (.leaf leaf_relativeHlawka330Band2Box0190_77)))))))))
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0190_78)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0190_79)
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0190_80)
                      (.split 1 true
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band2Box0190_81)
                          (.leaf leaf_relativeHlawka330Band2Box0190_82))
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band2Box0190_83)
                          (.leaf leaf_relativeHlawka330Band2Box0190_84))))
                    (.leaf leaf_relativeHlawka330Band2Box0190_85)))))
            (.split 2 false
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0190_86)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0190_87)
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0190_88)
                      (.split 2 true
                        (.split 1 true
                          (.leaf leaf_relativeHlawka330Band2Box0190_89)
                          (.leaf leaf_relativeHlawka330Band2Box0190_90))
                        (.split 1 true
                          (.leaf leaf_relativeHlawka330Band2Box0190_91)
                          (.leaf leaf_relativeHlawka330Band2Box0190_92))))
                    (.leaf leaf_relativeHlawka330Band2Box0190_93))))
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0190_94)
                (.split 1 false
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band2Box0190_95)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka330Band2Box0190_96)
                        (.leaf leaf_relativeHlawka330Band2Box0190_97)))
                    (.leaf leaf_relativeHlawka330Band2Box0190_98))
                  (.leaf leaf_relativeHlawka330Band2Box0190_99)))))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0190_100)
              (.leaf leaf_relativeHlawka330Band2Box0190_101))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0190_102)
              (.leaf leaf_relativeHlawka330Band2Box0190_103))))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0190_104)
            (.leaf leaf_relativeHlawka330Band2Box0190_105))
          (.leaf leaf_relativeHlawka330Band2Box0190_106)))
      (.leaf leaf_relativeHlawka330Band2Box0190_107))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band2Box0190_108)
      (.leaf leaf_relativeHlawka330Band2Box0190_109))

private def supportIndex_relativeHlawka330Band2Box0190 {n : ℕ} (start : ℕ) (h : start+n≤510)
    (j : Fin n) : Fin 510 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0190_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 0 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 64 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through192 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 128 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through256 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 192 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through320 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 256 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through384 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 320 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through448 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 384 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190_through510 : ∀ j : Fin 62, ((model_relativeHlawka330Band2Box0190.support (supportIndex_relativeHlawka330Band2Box0190 448 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0190 : ∀ j, ((model_relativeHlawka330Band2Box0190.support j).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through192 a
    rwa [hEq] at hValid
  by_cases ht256 : j.val<256
  · let a : Fin 64 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through256 a
    rwa [hEq] at hValid
  by_cases ht320 : j.val<320
  · let a : Fin 64 := ⟨j.val-256,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 256 (by decide) a=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through320 a
    rwa [hEq] at hValid
  by_cases ht384 : j.val<384
  · let a : Fin 64 := ⟨j.val-320,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 320 (by decide) a=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through384 a
    rwa [hEq] at hValid
  by_cases ht448 : j.val<448
  · let a : Fin 64 := ⟨j.val-384,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 384 (by decide) a=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through448 a
    rwa [hEq] at hValid
  by_cases ht510 : j.val<510
  · let a : Fin 62 := ⟨j.val-448,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0190 448 (by decide) a=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0190_through510 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0190_0_valid : leaf_relativeHlawka330Band2Box0190_0.Valid model_relativeHlawka330Band2Box0190 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_1_valid : leaf_relativeHlawka330Band2Box0190_1.Valid model_relativeHlawka330Band2Box0190 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_2_valid : leaf_relativeHlawka330Band2Box0190_2.Valid model_relativeHlawka330Band2Box0190 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_3_valid : leaf_relativeHlawka330Band2Box0190_3.Valid model_relativeHlawka330Band2Box0190 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_4_valid : leaf_relativeHlawka330Band2Box0190_4.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_5_valid : leaf_relativeHlawka330Band2Box0190_5.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_6_valid : leaf_relativeHlawka330Band2Box0190_6.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_7_valid : leaf_relativeHlawka330Band2Box0190_7.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_8_valid : leaf_relativeHlawka330Band2Box0190_8.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_9_valid : leaf_relativeHlawka330Band2Box0190_9.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_10_valid : leaf_relativeHlawka330Band2Box0190_10.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_11_valid : leaf_relativeHlawka330Band2Box0190_11.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_12_valid : leaf_relativeHlawka330Band2Box0190_12.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_13_valid : leaf_relativeHlawka330Band2Box0190_13.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_14_valid : leaf_relativeHlawka330Band2Box0190_14.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_15_valid : leaf_relativeHlawka330Band2Box0190_15.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_16_valid : leaf_relativeHlawka330Band2Box0190_16.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_17_valid : leaf_relativeHlawka330Band2Box0190_17.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_18_valid : leaf_relativeHlawka330Band2Box0190_18.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_19_valid : leaf_relativeHlawka330Band2Box0190_19.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_20_valid : leaf_relativeHlawka330Band2Box0190_20.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_20 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_21_valid : leaf_relativeHlawka330Band2Box0190_21.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_21 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_22_valid : leaf_relativeHlawka330Band2Box0190_22.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_22 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_23_valid : leaf_relativeHlawka330Band2Box0190_23.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_23 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_24_valid : leaf_relativeHlawka330Band2Box0190_24.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0190_24 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_25_valid : leaf_relativeHlawka330Band2Box0190_25.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_25 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_26_valid : leaf_relativeHlawka330Band2Box0190_26.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_26 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_27_valid : leaf_relativeHlawka330Band2Box0190_27.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_27 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_28_valid : leaf_relativeHlawka330Band2Box0190_28.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_28 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_29_valid : leaf_relativeHlawka330Band2Box0190_29.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_29 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_30_valid : leaf_relativeHlawka330Band2Box0190_30.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_30 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_31_valid : leaf_relativeHlawka330Band2Box0190_31.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_31 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_32_valid : leaf_relativeHlawka330Band2Box0190_32.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_32 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_33_valid : leaf_relativeHlawka330Band2Box0190_33.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_33 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_34_valid : leaf_relativeHlawka330Band2Box0190_34.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_34 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_35_valid : leaf_relativeHlawka330Band2Box0190_35.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_35 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_36_valid : leaf_relativeHlawka330Band2Box0190_36.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_36 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_37_valid : leaf_relativeHlawka330Band2Box0190_37.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_37 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_38_valid : leaf_relativeHlawka330Band2Box0190_38.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_38 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_39_valid : leaf_relativeHlawka330Band2Box0190_39.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_39 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_40_valid : leaf_relativeHlawka330Band2Box0190_40.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_40 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_41_valid : leaf_relativeHlawka330Band2Box0190_41.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_41 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_42_valid : leaf_relativeHlawka330Band2Box0190_42.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_42 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_43_valid : leaf_relativeHlawka330Band2Box0190_43.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_43 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_44_valid : leaf_relativeHlawka330Band2Box0190_44.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_44 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_45_valid : leaf_relativeHlawka330Band2Box0190_45.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_45 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_46_valid : leaf_relativeHlawka330Band2Box0190_46.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_46 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_47_valid : leaf_relativeHlawka330Band2Box0190_47.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_47 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_48_valid : leaf_relativeHlawka330Band2Box0190_48.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_48 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_49_valid : leaf_relativeHlawka330Band2Box0190_49.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_49 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_50_valid : leaf_relativeHlawka330Band2Box0190_50.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_50 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_51_valid : leaf_relativeHlawka330Band2Box0190_51.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_51 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_52_valid : leaf_relativeHlawka330Band2Box0190_52.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_52 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_53_valid : leaf_relativeHlawka330Band2Box0190_53.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_53 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_54_valid : leaf_relativeHlawka330Band2Box0190_54.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_54 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_55_valid : leaf_relativeHlawka330Band2Box0190_55.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_55 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_56_valid : leaf_relativeHlawka330Band2Box0190_56.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_56 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_57_valid : leaf_relativeHlawka330Band2Box0190_57.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_57 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_58_valid : leaf_relativeHlawka330Band2Box0190_58.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_58 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_59_valid : leaf_relativeHlawka330Band2Box0190_59.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_59 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_60_valid : leaf_relativeHlawka330Band2Box0190_60.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_60 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_61_valid : leaf_relativeHlawka330Band2Box0190_61.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_61 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_62_valid : leaf_relativeHlawka330Band2Box0190_62.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_62 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_63_valid : leaf_relativeHlawka330Band2Box0190_63.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_63 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_64_valid : leaf_relativeHlawka330Band2Box0190_64.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_64 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_65_valid : leaf_relativeHlawka330Band2Box0190_65.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_65 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_66_valid : leaf_relativeHlawka330Band2Box0190_66.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_66 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_67_valid : leaf_relativeHlawka330Band2Box0190_67.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_67 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_68_valid : leaf_relativeHlawka330Band2Box0190_68.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_68 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_69_valid : leaf_relativeHlawka330Band2Box0190_69.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_69 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_70_valid : leaf_relativeHlawka330Band2Box0190_70.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_70 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_71_valid : leaf_relativeHlawka330Band2Box0190_71.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_71 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_72_valid : leaf_relativeHlawka330Band2Box0190_72.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_72 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_73_valid : leaf_relativeHlawka330Band2Box0190_73.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_73 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_74_valid : leaf_relativeHlawka330Band2Box0190_74.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_74 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_75_valid : leaf_relativeHlawka330Band2Box0190_75.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_75 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_76_valid : leaf_relativeHlawka330Band2Box0190_76.Valid model_relativeHlawka330Band2Box0190 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_76 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_77_valid : leaf_relativeHlawka330Band2Box0190_77.Valid model_relativeHlawka330Band2Box0190 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_77 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_78_valid : leaf_relativeHlawka330Band2Box0190_78.Valid model_relativeHlawka330Band2Box0190 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_78 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_79_valid : leaf_relativeHlawka330Band2Box0190_79.Valid model_relativeHlawka330Band2Box0190 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0190_79 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_80_valid : leaf_relativeHlawka330Band2Box0190_80.Valid model_relativeHlawka330Band2Box0190 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_80 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_81_valid : leaf_relativeHlawka330Band2Box0190_81.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_81 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_82_valid : leaf_relativeHlawka330Band2Box0190_82.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_82 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_83_valid : leaf_relativeHlawka330Band2Box0190_83.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_83 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_84_valid : leaf_relativeHlawka330Band2Box0190_84.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_84 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_85_valid : leaf_relativeHlawka330Band2Box0190_85.Valid model_relativeHlawka330Band2Box0190 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_85 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_86_valid : leaf_relativeHlawka330Band2Box0190_86.Valid model_relativeHlawka330Band2Box0190 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_86 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_87_valid : leaf_relativeHlawka330Band2Box0190_87.Valid model_relativeHlawka330Band2Box0190 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_87 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_88_valid : leaf_relativeHlawka330Band2Box0190_88.Valid model_relativeHlawka330Band2Box0190 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_88 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_89_valid : leaf_relativeHlawka330Band2Box0190_89.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_89 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_90_valid : leaf_relativeHlawka330Band2Box0190_90.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_90 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_91_valid : leaf_relativeHlawka330Band2Box0190_91.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band2Box0190_91 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_92_valid : leaf_relativeHlawka330Band2Box0190_92.Valid model_relativeHlawka330Band2Box0190 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band2Box0190_92 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_93_valid : leaf_relativeHlawka330Band2Box0190_93.Valid model_relativeHlawka330Band2Box0190 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_93 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_94_valid : leaf_relativeHlawka330Band2Box0190_94.Valid model_relativeHlawka330Band2Box0190 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0190_94 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_95_valid : leaf_relativeHlawka330Band2Box0190_95.Valid model_relativeHlawka330Band2Box0190 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_95 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_96_valid : leaf_relativeHlawka330Band2Box0190_96.Valid model_relativeHlawka330Band2Box0190 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0190_96 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_97_valid : leaf_relativeHlawka330Band2Box0190_97.Valid model_relativeHlawka330Band2Box0190 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_97 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_98_valid : leaf_relativeHlawka330Band2Box0190_98.Valid model_relativeHlawka330Band2Box0190 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_98 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_99_valid : leaf_relativeHlawka330Band2Box0190_99.Valid model_relativeHlawka330Band2Box0190 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_99 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_100_valid : leaf_relativeHlawka330Band2Box0190_100.Valid model_relativeHlawka330Band2Box0190 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_100 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_101_valid : leaf_relativeHlawka330Band2Box0190_101.Valid model_relativeHlawka330Band2Box0190 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_101 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_102_valid : leaf_relativeHlawka330Band2Box0190_102.Valid model_relativeHlawka330Band2Box0190 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_102 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_103_valid : leaf_relativeHlawka330Band2Box0190_103.Valid model_relativeHlawka330Band2Box0190 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_103 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_104_valid : leaf_relativeHlawka330Band2Box0190_104.Valid model_relativeHlawka330Band2Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0190_104 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_105_valid : leaf_relativeHlawka330Band2Box0190_105.Valid model_relativeHlawka330Band2Box0190 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0190_105 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_106_valid : leaf_relativeHlawka330Band2Box0190_106.Valid model_relativeHlawka330Band2Box0190 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0190_106 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_107_valid : leaf_relativeHlawka330Band2Box0190_107.Valid model_relativeHlawka330Band2Box0190 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0190_107 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_108_valid : leaf_relativeHlawka330Band2Box0190_108.Valid model_relativeHlawka330Band2Box0190 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band2Box0190_108 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0190_109_valid : leaf_relativeHlawka330Band2Box0190_109.Valid model_relativeHlawka330Band2Box0190 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0190) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0190_109 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0190 : tree_relativeHlawka330Band2Box0190.Valid model_relativeHlawka330Band2Box0190 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0190_0_valid,⟨leaf_relativeHlawka330Band2Box0190_1_valid,⟨leaf_relativeHlawka330Band2Box0190_2_valid,⟨leaf_relativeHlawka330Band2Box0190_3_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0190_4_valid,⟨leaf_relativeHlawka330Band2Box0190_5_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_6_valid,⟨leaf_relativeHlawka330Band2Box0190_7_valid,⟨leaf_relativeHlawka330Band2Box0190_8_valid,⟨leaf_relativeHlawka330Band2Box0190_9_valid,⟨leaf_relativeHlawka330Band2Box0190_10_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_11_valid,leaf_relativeHlawka330Band2Box0190_12_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_13_valid,leaf_relativeHlawka330Band2Box0190_14_valid⟩⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0190_15_valid,leaf_relativeHlawka330Band2Box0190_16_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_17_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_18_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_19_valid,⟨leaf_relativeHlawka330Band2Box0190_20_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_21_valid,⟨leaf_relativeHlawka330Band2Box0190_22_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_23_valid,leaf_relativeHlawka330Band2Box0190_24_valid⟩,leaf_relativeHlawka330Band2Box0190_25_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_26_valid,leaf_relativeHlawka330Band2Box0190_27_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_28_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_29_valid⟩⟩,leaf_relativeHlawka330Band2Box0190_30_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0190_31_valid,⟨leaf_relativeHlawka330Band2Box0190_32_valid,⟨leaf_relativeHlawka330Band2Box0190_33_valid,⟨leaf_relativeHlawka330Band2Box0190_34_valid,leaf_relativeHlawka330Band2Box0190_35_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_36_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0190_37_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_38_valid,⟨leaf_relativeHlawka330Band2Box0190_39_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_40_valid,⟨leaf_relativeHlawka330Band2Box0190_41_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_42_valid,⟨leaf_relativeHlawka330Band2Box0190_43_valid,leaf_relativeHlawka330Band2Box0190_44_valid⟩⟩,leaf_relativeHlawka330Band2Box0190_45_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_46_valid,leaf_relativeHlawka330Band2Box0190_47_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_48_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0190_49_valid,⟨leaf_relativeHlawka330Band2Box0190_50_valid,leaf_relativeHlawka330Band2Box0190_51_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_52_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0190_53_valid,⟨leaf_relativeHlawka330Band2Box0190_54_valid,leaf_relativeHlawka330Band2Box0190_55_valid⟩⟩,leaf_relativeHlawka330Band2Box0190_56_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0190_57_valid,⟨leaf_relativeHlawka330Band2Box0190_58_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_59_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_60_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_61_valid,leaf_relativeHlawka330Band2Box0190_62_valid⟩,leaf_relativeHlawka330Band2Box0190_63_valid⟩⟩,leaf_relativeHlawka330Band2Box0190_64_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_65_valid,leaf_relativeHlawka330Band2Box0190_66_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_67_valid⟩,leaf_relativeHlawka330Band2Box0190_68_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_69_valid⟩,leaf_relativeHlawka330Band2Box0190_70_valid⟩,leaf_relativeHlawka330Band2Box0190_71_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_72_valid,⟨leaf_relativeHlawka330Band2Box0190_73_valid,⟨leaf_relativeHlawka330Band2Box0190_74_valid,leaf_relativeHlawka330Band2Box0190_75_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_76_valid⟩,leaf_relativeHlawka330Band2Box0190_77_valid⟩⟩⟩⟩⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0190_78_valid,⟨leaf_relativeHlawka330Band2Box0190_79_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_80_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_81_valid,leaf_relativeHlawka330Band2Box0190_82_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_83_valid,leaf_relativeHlawka330Band2Box0190_84_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_85_valid⟩⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0190_86_valid,⟨leaf_relativeHlawka330Band2Box0190_87_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_88_valid,⟨⟨leaf_relativeHlawka330Band2Box0190_89_valid,leaf_relativeHlawka330Band2Box0190_90_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_91_valid,leaf_relativeHlawka330Band2Box0190_92_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0190_93_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band2Box0190_94_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0190_95_valid,⟨leaf_relativeHlawka330Band2Box0190_96_valid,leaf_relativeHlawka330Band2Box0190_97_valid⟩⟩,leaf_relativeHlawka330Band2Box0190_98_valid⟩,leaf_relativeHlawka330Band2Box0190_99_valid⟩⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0190_100_valid,leaf_relativeHlawka330Band2Box0190_101_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_102_valid,leaf_relativeHlawka330Band2Box0190_103_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0190_104_valid,leaf_relativeHlawka330Band2Box0190_105_valid⟩,leaf_relativeHlawka330Band2Box0190_106_valid⟩⟩,leaf_relativeHlawka330Band2Box0190_107_valid⟩,⟨leaf_relativeHlawka330Band2Box0190_108_valid,leaf_relativeHlawka330Band2Box0190_109_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0190 (p : ℝ) (hpa : (109/32 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0190.orders model_relativeHlawka330Band2Box0190.signs := by
    simpa only [model_relativeHlawka330Band2Box0190,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0190.orders model_relativeHlawka330Band2Box0190.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0190.orders model_relativeHlawka330Band2Box0190.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0190.caps j).Valid (109/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0190_0_valid
    · exact cap_relativeHlawka330Band2Box0190_1_valid
    · exact cap_relativeHlawka330Band2Box0190_2_valid
    · exact cap_relativeHlawka330Band2Box0190_3_valid
    · exact cap_relativeHlawka330Band2Box0190_4_valid
    · exact cap_relativeHlawka330Band2Box0190_5_valid
    · exact cap_relativeHlawka330Band2Box0190_6_valid
    · exact cap_relativeHlawka330Band2Box0190_7_valid
    · exact cap_relativeHlawka330Band2Box0190_8_valid
    · exact cap_relativeHlawka330Band2Box0190_9_valid
    · exact cap_relativeHlawka330Band2Box0190_10_valid
    · exact cap_relativeHlawka330Band2Box0190_11_valid
    · exact cap_relativeHlawka330Band2Box0190_12_valid
    · exact cap_relativeHlawka330Band2Box0190_13_valid
    · exact cap_relativeHlawka330Band2Box0190_14_valid
    · exact cap_relativeHlawka330Band2Box0190_15_valid
    · exact cap_relativeHlawka330Band2Box0190_16_valid
    · exact cap_relativeHlawka330Band2Box0190_17_valid
    · exact cap_relativeHlawka330Band2Box0190_18_valid
    · exact cap_relativeHlawka330Band2Box0190_19_valid
    · exact cap_relativeHlawka330Band2Box0190_20_valid
    · exact cap_relativeHlawka330Band2Box0190_21_valid
    · exact cap_relativeHlawka330Band2Box0190_22_valid
    · exact cap_relativeHlawka330Band2Box0190_23_valid
    · exact cap_relativeHlawka330Band2Box0190_24_valid
    · exact cap_relativeHlawka330Band2Box0190_25_valid
    · exact cap_relativeHlawka330Band2Box0190_26_valid
    · exact cap_relativeHlawka330Band2Box0190_27_valid
    · exact cap_relativeHlawka330Band2Box0190_28_valid
    · exact cap_relativeHlawka330Band2Box0190_29_valid
    · exact cap_relativeHlawka330Band2Box0190_30_valid
    · exact cap_relativeHlawka330Band2Box0190_31_valid
    · exact cap_relativeHlawka330Band2Box0190_32_valid
    · exact cap_relativeHlawka330Band2Box0190_33_valid
    · exact cap_relativeHlawka330Band2Box0190_34_valid
    · exact cap_relativeHlawka330Band2Box0190_35_valid
    · exact cap_relativeHlawka330Band2Box0190_36_valid
    · exact cap_relativeHlawka330Band2Box0190_37_valid
    · exact cap_relativeHlawka330Band2Box0190_38_valid
    · exact cap_relativeHlawka330Band2Box0190_39_valid
    · exact cap_relativeHlawka330Band2Box0190_40_valid
    · exact cap_relativeHlawka330Band2Box0190_41_valid
    · exact cap_relativeHlawka330Band2Box0190_42_valid
    · exact cap_relativeHlawka330Band2Box0190_43_valid
  have hExtra : model_relativeHlawka330Band2Box0190.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0190.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0190,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0190.signs i (model_relativeHlawka330Band2Box0190.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0190 p (109/32 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n128,support_relativeHlawka330Band2Box0190,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0190 valid_relativeHlawka330Band2Box0190
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (109/32 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0190 p ha hb X h he ht

#print axioms solution
