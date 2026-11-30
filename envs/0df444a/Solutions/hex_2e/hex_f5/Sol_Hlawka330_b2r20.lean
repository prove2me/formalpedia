-- Prove2me | solution 1 for Hlawka330.b2r20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:29:40.915674+00:00
-- url     : https://prove2.me/submissions/353c0c03-544b-4e3b-844c-2f152e04e29c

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
private def cap_relativeHlawka330Band2Box0200_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(520747/50000000:ℚ),(520747/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_0_valid : cap_relativeHlawka330Band2Box0200_0.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_0) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(520747/50000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_1_valid : cap_relativeHlawka330Band2Box0200_1.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_1) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(197031/100000000:ℚ),(520747/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_2_valid : cap_relativeHlawka330Band2Box0200_2.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_2) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995777689401/2000000000000:ℚ),(1040879/100000000:ℚ),(471489/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_3_valid : cap_relativeHlawka330Band2Box0200_3.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_3) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(197031/100000000:ℚ),(197031/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_4_valid : cap_relativeHlawka330Band2Box0200_4.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_4) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978888441109/10000000000000:ℚ),(471489/25000000:ℚ),(98457/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_5_valid : cap_relativeHlawka330Band2Box0200_5.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_5) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978888441109/10000000000000:ℚ),(98457/50000000:ℚ),(471489/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_6_valid : cap_relativeHlawka330Band2Box0200_6.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_6) (p:=(109/32:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1991560644401/2000000000000:ℚ),(471211/25000000:ℚ),(471211/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_7_valid : cap_relativeHlawka330Band2Box0200_7.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_7) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0200_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995777689401/2000000000000:ℚ),(471489/25000000:ℚ),(1040879/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0200_8_valid : cap_relativeHlawka330Band2Box0200_8.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0200_8) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(88967862091/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(88967862091/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0200 : ChartReplay 128 99 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n128 (by decide) (273/193:ℚ) 4976347958873230207771442317429253985326953806656069086596513018485172518182664217133186822979286332836720935731423022418748569336683080049503514862074688404059108614606573089247130390562588255325860848772481854649003974559007956039078965162146146000746513104506183736839775643704332206120145775915655651024108566938354353426646997464058024149057823986464054530785410325250140672872737986633004707687818480314402746240088538435199505506819592528328544672129625955131678686305708470122648046470340746817406799231437236070160360158633639480117320946082885240915736061309922864399595854395675182767230768001389997800637465043495761820477225834293323702056212572959499283174386958959997309812376635094783349023826603628149938797753209569034931536796085473216731120079336269546281824366253187353219590051466431443421036269402316227010268408968056142483653740996883924343749223551860555146512694516254706179779561464180743756743563545660256319652104074676511507064148581423559933222241112472403664671970791239409513933201918903732075548421308292414727251174449050870357992406666704757812304204689515215346436253937664377505940562245999590662735390547314781350344495096171092805466184962373091079092586807840206562447800617533460556726667534155909325676446854055281412544806607382072677808012399202946916833571018244198902116176088307079381237272681184261939809677118279473347688066316391849559682303099475268531794582433608535794895873023845755472014449381016963732073796993131081868217611959315000428233459162621754846812518832853461603730765693566344998035677195812252853147264122792794336129144490552214944052706043182432555699820035075311846615738218438991837115708276580773286714787393388174769868993099454951375623422819104841391841510766460498001582080247571567242046141930598505905827576325594971460926680024261888797193794199556269486885185070073636761486779339587130378745805277999174623604894958988424825630158401456215390497502411253724135272152645157563141382606830826480543368634013177960211228008842529167381759903200036663265942766220782433608256850074959863183688484713793569606789039523602821698259494662551444768465739956025529273045619078606855171778587311542173843993564137878311770479377940300479542191005863830675208662830233853208315788665865555644279495083747519898807725121588023821330402269243733780152143872179618067818204027903789678977568811555670446740360241727351617708942448132863640523771660951145108578308964849334574230190184702770859595585185377036387164985666625562301450832547644963426442216053020227825170002411726753895503071196 j.val
  caps := ![cap_relativeHlawka330Band2Box0200_0,cap_relativeHlawka330Band2Box0200_1,cap_relativeHlawka330Band2Box0200_2,cap_relativeHlawka330Band2Box0200_3,cap_relativeHlawka330Band2Box0200_4,cap_relativeHlawka330Band2Box0200_5,cap_relativeHlawka330Band2Box0200_6,cap_relativeHlawka330Band2Box0200_7,cap_relativeHlawka330Band2Box0200_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0200_0 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844638110244337338698471686824959056956423630446142917082868703493605377514159602867124062754488051452675284666973990438213951607105723115293847186505674424259933324247819650097893554029374142784447115804513277269897088403208444655435350071390464 (-4102660757612556314077857/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_1 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3841679074652021913417937448929608954547709836212348524592132016304265940113212217760792443304755955763352188232776658173574969937199594460206482557569015710837958210174224264310826890439010579148633346314239379071113972508366781505023641517895936 (-4099503063869484930591333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_2 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844812077699014050854133090521589801851290061150906224007618680785631422261923918081152085105843263364281732328503222194022994760635880913826369776971553714027245575811391890213920717340853756274772291629264940795555518035580287944664518314766596 (-410284630015419792971709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_3 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3839810467794932675951507742988987207950153029817111150375243161443954832634324501787305515751560799494850271117345349185209055778518569375086604368525857147192139309996223074127379820712919157961124880930703097743231805696716886349948517041205378 (-4097509132764278867241561/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_4 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3845347550514291927363187486210401469137677948949749082831114126895638340678187242994053153886095998681426359852625524401237111700743000332485882516492504310690915974439976994979515921251089679556230892713494924349350869961535369459077505709060356 (-410341773695563867706709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_5 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3840779674111523818776707610655163217194851950067874985082551513216507282889502682976561762143188176784267104557953976865993799534379829318362058523037901394119051905161631631327472040264972071192482632014413987724382551643563399037881389919887490 (-2049271622846805007249471/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_6 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844175568836919355227391548971041220789218367066524493778244336051598540225848502392136182158115484736351207900094195497620777097404587165635315606049080537104580650910230493111004432964866248543012894520709363814337225335775448242820770744316162 (-2051083512424896816736857/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_7 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844572445930332450994558640619347815467331503884265758848704655460924041990309805465650871370811542132395918039213940422638118417729904435730371996572821838674239590336677256482133058356688233839498792966915475811404129022866227074142430483525890 (-2051295301196483527177783/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_8 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844426973818583824651152712915296888777903785391840082215542146340757426577761219875322316767379608775132997846248479649769720806661668809322669540872023842459137360940259574111345933227687770183914122514008949190657756615390928550684570239705216 (-820487073829789672994637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_9 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3843149684397648365668383884393000465544263723027446576680444671360549236839627760133056447002653232246352130540058598819148666884710769515589068810977019895314461419386459184341566512145076149631613770615198639167061431956365043391917098371727488 (-4101072383711989991629809/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_10 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3843687970281515102914769807375069304724089270487015249235438371502831557565677470472037020564150013945478898162673352032529283344399294446537007790311557496867662032001915880000219876786516010317996028901576835149048994546758352725999086253977858 (-410164673484772946206709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_11 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844305256508252279278366960108726074637758122467918772327156504524170399796166029163620457022162803180479894556812350137791647305580177720999987155255865416997791171578477935168740758798994823668315281197813789282575880980538856465533106935116034 (-820461100959130177139637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_12 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3844921995749430754953658275950300445676307582576217722989734457701818598189767486275415056465193834683538677773266606809948920188466217236952459273466372498326363842883433490701566035320832419509680266928286439423872531916720359317172317840027906 (-820592727422096245116219/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0200_13 : ReplayLeaf 99 9 := (decodeReplayLeaf 16 3845275244232785201700489350106877976141044728271497724280180780213760609828829098992303723162981135370308732318521659513513543975487633251744465350201109339445312851075426931353695185591788562065875404380930095797351391662199706118058943478718592 (-410334055064667047691219/92650000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0200 : ChartTree 99 9 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0200_0)
      (.leaf leaf_relativeHlawka330Band2Box0200_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0200_2)
              (.leaf leaf_relativeHlawka330Band2Box0200_3))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0200_4)
              (.leaf leaf_relativeHlawka330Band2Box0200_5)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0200_6)
            (.leaf leaf_relativeHlawka330Band2Box0200_7)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0200_8)
          (.leaf leaf_relativeHlawka330Band2Box0200_9)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0200_10)
            (.leaf leaf_relativeHlawka330Band2Box0200_11))
          (.leaf leaf_relativeHlawka330Band2Box0200_12))
        (.leaf leaf_relativeHlawka330Band2Box0200_13)))

private def supportIndex_relativeHlawka330Band2Box0200 {n : ℕ} (start : ℕ) (h : start+n≤99)
    (j : Fin n) : Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0200_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0200.support (supportIndex_relativeHlawka330Band2Box0200 0 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0200_through99 : ∀ j : Fin 35, ((model_relativeHlawka330Band2Box0200.support (supportIndex_relativeHlawka330Band2Box0200 64 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0200 : ∀ j, ((model_relativeHlawka330Band2Box0200.support j).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0200 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0200_through64 a
    rwa [hEq] at hValid
  by_cases ht99 : j.val<99
  · let a : Fin 35 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0200 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0200_through99 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0200_0_valid : leaf_relativeHlawka330Band2Box0200_0.Valid model_relativeHlawka330Band2Box0200 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0200_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_1_valid : leaf_relativeHlawka330Band2Box0200_1.Valid model_relativeHlawka330Band2Box0200 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0200_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_2_valid : leaf_relativeHlawka330Band2Box0200_2.Valid model_relativeHlawka330Band2Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0200_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_3_valid : leaf_relativeHlawka330Band2Box0200_3.Valid model_relativeHlawka330Band2Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0200_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_4_valid : leaf_relativeHlawka330Band2Box0200_4.Valid model_relativeHlawka330Band2Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0200_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_5_valid : leaf_relativeHlawka330Band2Box0200_5.Valid model_relativeHlawka330Band2Box0200 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0200_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_6_valid : leaf_relativeHlawka330Band2Box0200_6.Valid model_relativeHlawka330Band2Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0200_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_7_valid : leaf_relativeHlawka330Band2Box0200_7.Valid model_relativeHlawka330Band2Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0200_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_8_valid : leaf_relativeHlawka330Band2Box0200_8.Valid model_relativeHlawka330Band2Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0200_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_9_valid : leaf_relativeHlawka330Band2Box0200_9.Valid model_relativeHlawka330Band2Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0200_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_10_valid : leaf_relativeHlawka330Band2Box0200_10.Valid model_relativeHlawka330Band2Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0200_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_11_valid : leaf_relativeHlawka330Band2Box0200_11.Valid model_relativeHlawka330Band2Box0200 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0200_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_12_valid : leaf_relativeHlawka330Band2Box0200_12.Valid model_relativeHlawka330Band2Box0200 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0200_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0200_13_valid : leaf_relativeHlawka330Band2Box0200_13.Valid model_relativeHlawka330Band2Box0200 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0200) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0200_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0200 : tree_relativeHlawka330Band2Box0200.Valid model_relativeHlawka330Band2Box0200 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0200_0_valid,leaf_relativeHlawka330Band2Box0200_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0200_2_valid,leaf_relativeHlawka330Band2Box0200_3_valid⟩,⟨leaf_relativeHlawka330Band2Box0200_4_valid,leaf_relativeHlawka330Band2Box0200_5_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0200_6_valid,leaf_relativeHlawka330Band2Box0200_7_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0200_8_valid,leaf_relativeHlawka330Band2Box0200_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0200_10_valid,leaf_relativeHlawka330Band2Box0200_11_valid⟩,leaf_relativeHlawka330Band2Box0200_12_valid⟩,leaf_relativeHlawka330Band2Box0200_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0200 (p : ℝ) (hpa : (109/32 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0200.orders model_relativeHlawka330Band2Box0200.signs := by
    simpa only [model_relativeHlawka330Band2Box0200,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0200.orders model_relativeHlawka330Band2Box0200.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0200.orders model_relativeHlawka330Band2Box0200.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0200.caps j).Valid (109/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0200_0_valid
    · exact cap_relativeHlawka330Band2Box0200_1_valid
    · exact cap_relativeHlawka330Band2Box0200_2_valid
    · exact cap_relativeHlawka330Band2Box0200_3_valid
    · exact cap_relativeHlawka330Band2Box0200_4_valid
    · exact cap_relativeHlawka330Band2Box0200_5_valid
    · exact cap_relativeHlawka330Band2Box0200_6_valid
    · exact cap_relativeHlawka330Band2Box0200_7_valid
    · exact cap_relativeHlawka330Band2Box0200_8_valid
  have hExtra : model_relativeHlawka330Band2Box0200.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0200.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0200,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0200.signs i (model_relativeHlawka330Band2Box0200.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0200 p (109/32 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n128,support_relativeHlawka330Band2Box0200,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0200 valid_relativeHlawka330Band2Box0200
private def cap_relativeHlawka330Band2Box0201_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4989444220389/5000000000000:ℚ),(471489/25000000:ℚ),(37157/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0201_6_valid : cap_relativeHlawka330Band2Box0201_6.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0201_6) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0201_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9985808455801/10000000000000:ℚ),(1172597/100000000:ℚ),(5573/1562500:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0201_7_valid : cap_relativeHlawka330Band2Box0201_7.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0201_7) (p:=(109/32:ℚ)) (caps:=![⟨(524480987/625000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(524480987/625000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0201_8 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2489766333783/2500000000000:ℚ),(1299553/50000000:ℚ),(89011/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0201_8_valid : cap_relativeHlawka330Band2Box0201_8.Valid (109/32 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0201_8) (p:=(109/32:ℚ)) (caps:=![⟨(33393395641/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(33393395641/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(791528049/10000000000000:ℚ)⟩,⟨(88967862091/10000000000000:ℚ),(524480987/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0201 : ChartReplay 128 144 12 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative273d80n128 (by decide) (273/193:ℚ) 24121597006801546111392202339915244980429515980336220165333029666957246654820493674768402071799436779213763608670305282771904051483711791537394712205064565969437985166789309244593487238739820594651996568278318471853297058631352044210410344661049389621099354937514616536870059892615842245829613684601388673697468021089344272045752877398362054970585314637539981043339027788856682913421045794300126800783114580446641596484794865995903302268032729459927765205922400307595991520663033869064686858681696857834853350802873722171370628357733849130116647380206768666784444223859391021479750776901545739115881053518885863437398065899102893461250279522268349748764480796716755669306013720695987188741768675349382700688149136028344780632716187414184196313096258039939611462859787379660271030724155162164136395368202540987315734023082787083795651538850920332230428146308953131446464398676372714420434889801237672536966174158784512460345874238698589040554764926795114563742681856112036397473323879828733414425970787557337491289332248471272412628892701221818575536384045456666132537280435694104883905712160455991162141777733452504685604929585709081317019122098821064887047113453583496764493807084326552335355765982223821547481289774539448415973201289695674334378107059884528596640674775600988588458895499824260810504235277444632683243132985906877019860670474527621890770845693483524239717176438550248473460627101569666094927969199220079431073261762016987800096212639733258963884683559598480773137993094317445386388347908243764860765247773045470395487703916375511565125823419942461706615286472449068656043883146925849737764939275124518941872370240413564783174761729603336167384388182749007145379812605304521980987677611660578784804488602279159696942971615828606199341764539747069891402308189484517426519651435797386166706041310292458661877875936513525032088784600487690549127102964787877173578738624848490348466313438490625656746768982201176707248072795654225999141864643673936441423256398175206103188605033962071722616031423090889225181831990095439500187078806050979112541556260797787989393124778903859944103465691441877032293273186541733814241331427770069305757235382813724189280860868521042833954298190098184858700575990696935559813852980569127608898139436964837085043411674059680159795477139905893231236652376920417294731225120163467142311121822406962795871815198048574490856096413240434978071240335355551974834954603774631016951488163978534489314566925069684345891936783799693619174888193312427448250754590676872216830967335531165630111998608815773403251102071004298845985925512524737191669143967539166626638562540322031319676527866518128684404901369313752339648715700458118759344934983401063896409513526404887502855609670257584266087435945690872520678283721423848853614399636621064952597363328311762884495507087491859823192664084227163194794311375126286930212198710452233132468322826100996769231375679019868532522195097288947673525085300238436858618670495394842369416670949281251330775113566381651162746344076355806398797978276623287664655336301117733765955462527978609653181315680129320170799695648142201092512088956657408050180719530848205506802545067734639930257127818987365887026785318103235290414054090834823155263455502420728213884941546944481372174226690562966875188973302205336787764794661508301844616355281983900895251575289908450833645364438701204345541213774701967886024370812445136282901522441444023629134394225855884661794893890178146592314669933793727312315862394058524281872719500404963944273445976532798518783421656109498176905156758823038839196184435692577547619812399049896045406480420382857968451157066668795876461934383046957067128086951027139447100922372063272682069756254846403034677035897918901464822769894945581313 j.val
  caps := ![cap_relativeHlawka330Band2Box0200_4,cap_relativeHlawka330Band2Box0200_2,cap_relativeHlawka330Band2Box0200_5,cap_relativeHlawka330Band2Box0200_3,cap_relativeHlawka330Band2Box0200_1,cap_relativeHlawka330Band2Box0200_0,cap_relativeHlawka330Band2Box0201_6,cap_relativeHlawka330Band2Box0201_7,cap_relativeHlawka330Band2Box0201_8,cap_relativeHlawka330Band2Box0200_7,cap_relativeHlawka330Band2Box0200_8,cap_relativeHlawka330Band2Box0200_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0201_0 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844503421562179742328003325831131688707545799976771892868026384672023419725473073410518202859715658949244466703930880895505513432663022220927824136895421262866123450223441323477805129464805782605421515948278278360523305948430169685649916057956608 (-4102516964002717024742619/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_1 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844081565461574768734017924944381234553772419693469239307007791766488853469949761298415095668400084169241030751837501944364047121604987465166263751066141353547131047961826887214271978268191210599338623369563087544167995434886531924311009486082176 (-2051033364416369344642619/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_2 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844521315804036699997185615210087342104053191219726889855242727559127344716703358888135760337695867153205634173035214415866620651319966402632896148817602966332323967958958425032510692623763475371061084497742475251519440063936250831138429558665472 (-2051268017868583338642619/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_3 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844134440732272841198051177135950396000267992563855227870615440829134072244634068299836663337681043649469460866827430825150711785012803902755319441994077184162777625981173175510851435706306675357547911680390692498763226641224200837934362737967232 (-410212317493350912921709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_4 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3831742665222844175504756175256510396234344167697285371741539332379595093406519841856739232422648543216346089868458693999977111807238485598736964836443306461875200951602275639360360098496092155637609007879635803572404688756805331974161210252890242 (-4088899824755326006791333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_5 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845174077951311463136726522422502423923564341580193824897585421680986195020276624680708600403284982555807674178170950048484610921775701450560574141531949930028167447273376891283406583519562528065968710645432062846012272644357194042429033832853765 (-2051616312756997725124357/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_6 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845195670857424553209718805367354227705033163120901797340075692511472686135648062663739233152328501613194006355738216182560535314626457733765651451182124616697146262395474882634647964193005213819072295746882963787800509668398644523547603411742976 (-4103255599880027746409709/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_7 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844356803385450212791541824564480990995902795513906550848305207180517437963428844338595375170570342816599880462708953658734554153236277317983449171891680521183399680930794825175904287551831858713610163022734604336067917756254164564494209308467328 (-410236047829107774691709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_8 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845286027662376176572930834884713841468381230198206117501507035097559504371251570252061714129917488404680475041519486536907087024493328116116000000825080931182350046244699980922882621818761506371717222011401612664611335299954278856132501135241472 (-128229751592489743155771/28953125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_9 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845128886525369915104868921561766762734263228844606215793372742122038913151012311041229633546522009210451211827816563222222504232917195788063922907402051452943550362333946849301633416915436042633696481227572034628920699241300674937801051537748224 (-4103184490718308393149909/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_10 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3843897830407630650991932683014896502923750924731737709101493576560212038885013985575981537648806559375659917409264590180268295316525202419143557301693901549687648980727392133878674841725605383309657859486928675390345201551444361167536490785091840 (-2050935339447395479003899/463250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_11 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845037383655437779737916110864060561967221861449186476380304962899253873204310469331777680807003261742257198443009525162378340053024259293729333448738440704082427723286311791146816758989587863249772942196327584756152862874468486338405744300224640 (-4103086707980484702823413/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_12 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844248161634671260293903079584250158012397684929029863656083890557557553768818200354251584367714493422787501780659306302006569879134485902670132443494805388922993587951649120814704916271602103597372735420636603437506659266444320925075481213874432 (-4102244509499242055016333/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_13 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3843988708151210814499478878784796897589976998552537608513385525456808544345563581822423164307930910733172344397358046210434177999356633632819435463495615067514761078427516396820561045641414954548955862774237771106894298847812235970254071764168962 (-820393540780912834499637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_14 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844680905352592219231084052867638327654602999837510047379673234621923443418694183838465170919301206039680811536275704239475477092174919269796750807332178090872221912716407588885046242828650653451650347177732993244446985099985380841164339600503040 (-820541256126618186929637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_15 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844486308728263696628588011412911690084163150835115863344507407295612239456488432627470353750748902923906971118581524466853710155741353731976346915981400863990921884212761927051848674202107434176373101541950153697477604717822274396253345723265282 (-4102498602034743991280037/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_16 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845231068637167585275886752577765843535364024988040361687095131873556993066842278151335147225319145097585400594343914035393853253272067647812515650831835570642095292165051498207559842645780153506062160029445476512477122267140860772657307968757890 (-4103293397659436079692619/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_17 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3843849226833678475113343420582350884871261974159392306455695482041809405960781897326977001703781406768714387733953191105523417743196106158333976134080007775348402246666200528929003159458833366567380287310712318325808869456796682045453431036784900 (-410181878214945901136709/92650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_18 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3844329844811473970179405407413917003549081569986341081401025705917429042481558092874510607342539080024327572918676384919383614792083505843049203601595468178354764498529888320420120495652911697767268265319128300438464395062574851547233124086526212 (-820466341259831377319637/185300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_19 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845261647734605893766512532168298468719581714207947949159013408599323136407447553608322370393348714745162964855544543641773268908540160633017850852256462648267123264350562160982681676257423768571223640606463302116498759564111927823739183803740420 (-4103326046206252571929809/926500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0201_20 : ReplayLeaf 144 12 := (decodeReplayLeaf 16 3845043713059762795011013261930920405527818638904861244676431005420441216413256159063952789600268542647647758712933047195432648829209383309290866386057523947087467606062130293461851931043440457700479020157050131207042282668311156169250365260521602 (-820618692706925644201219/185300000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0201 : ChartTree 144 12 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0201_0)
            (.leaf leaf_relativeHlawka330Band2Box0201_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0201_2)
            (.leaf leaf_relativeHlawka330Band2Box0201_3)))
        (.leaf leaf_relativeHlawka330Band2Box0201_4))
      (.leaf leaf_relativeHlawka330Band2Box0201_5))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0201_6)
              (.leaf leaf_relativeHlawka330Band2Box0201_7))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0201_8)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0201_9)
                  (.leaf leaf_relativeHlawka330Band2Box0201_10)))
              (.leaf leaf_relativeHlawka330Band2Box0201_11)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0201_12)
              (.leaf leaf_relativeHlawka330Band2Box0201_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0201_14)
              (.leaf leaf_relativeHlawka330Band2Box0201_15))))
        (.leaf leaf_relativeHlawka330Band2Box0201_16))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0201_17)
            (.leaf leaf_relativeHlawka330Band2Box0201_18))
          (.leaf leaf_relativeHlawka330Band2Box0201_19))
        (.leaf leaf_relativeHlawka330Band2Box0201_20)))

private def supportIndex_relativeHlawka330Band2Box0201 {n : ℕ} (start : ℕ) (h : start+n≤144)
    (j : Fin n) : Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0201_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0201.support (supportIndex_relativeHlawka330Band2Box0201 0 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0201_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0201.support (supportIndex_relativeHlawka330Band2Box0201 64 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0201_through144 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0201.support (supportIndex_relativeHlawka330Band2Box0201 128 (by decide) j)).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0201 : ∀ j, ((model_relativeHlawka330Band2Box0201.support j).witness).Valid supportGridRelative273d80n128 (273/193:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0201 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0201_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0201 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0201_through128 a
    rwa [hEq] at hValid
  by_cases ht144 : j.val<144
  · let a : Fin 16 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0201 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0201_through144 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0201_0_valid : leaf_relativeHlawka330Band2Box0201_0.Valid model_relativeHlawka330Band2Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0201_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_1_valid : leaf_relativeHlawka330Band2Box0201_1.Valid model_relativeHlawka330Band2Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0201_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_2_valid : leaf_relativeHlawka330Band2Box0201_2.Valid model_relativeHlawka330Band2Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0201_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_3_valid : leaf_relativeHlawka330Band2Box0201_3.Valid model_relativeHlawka330Band2Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0201_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_4_valid : leaf_relativeHlawka330Band2Box0201_4.Valid model_relativeHlawka330Band2Box0201 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0201_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_5_valid : leaf_relativeHlawka330Band2Box0201_5.Valid model_relativeHlawka330Band2Box0201 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0201_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_6_valid : leaf_relativeHlawka330Band2Box0201_6.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0201_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_7_valid : leaf_relativeHlawka330Band2Box0201_7.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0201_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_8_valid : leaf_relativeHlawka330Band2Box0201_8.Valid model_relativeHlawka330Band2Box0201 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0201_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_9_valid : leaf_relativeHlawka330Band2Box0201_9.Valid model_relativeHlawka330Band2Box0201 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0201_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_10_valid : leaf_relativeHlawka330Band2Box0201_10.Valid model_relativeHlawka330Band2Box0201 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0201_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_11_valid : leaf_relativeHlawka330Band2Box0201_11.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0201_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_12_valid : leaf_relativeHlawka330Band2Box0201_12.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0201_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_13_valid : leaf_relativeHlawka330Band2Box0201_13.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0201_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_14_valid : leaf_relativeHlawka330Band2Box0201_14.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0201_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_15_valid : leaf_relativeHlawka330Band2Box0201_15.Valid model_relativeHlawka330Band2Box0201 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0201_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_16_valid : leaf_relativeHlawka330Band2Box0201_16.Valid model_relativeHlawka330Band2Box0201 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0201_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_17_valid : leaf_relativeHlawka330Band2Box0201_17.Valid model_relativeHlawka330Band2Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0201_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_18_valid : leaf_relativeHlawka330Band2Box0201_18.Valid model_relativeHlawka330Band2Box0201 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0201_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_19_valid : leaf_relativeHlawka330Band2Box0201_19.Valid model_relativeHlawka330Band2Box0201 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0201_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0201_20_valid : leaf_relativeHlawka330Band2Box0201_20.Valid model_relativeHlawka330Band2Box0201 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0201) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0201_20 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0201 : tree_relativeHlawka330Band2Box0201.Valid model_relativeHlawka330Band2Box0201 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0201_0_valid,leaf_relativeHlawka330Band2Box0201_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0201_2_valid,leaf_relativeHlawka330Band2Box0201_3_valid⟩⟩,leaf_relativeHlawka330Band2Box0201_4_valid⟩,leaf_relativeHlawka330Band2Box0201_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0201_6_valid,leaf_relativeHlawka330Band2Box0201_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0201_8_valid,⟨leaf_relativeHlawka330Band2Box0201_9_valid,leaf_relativeHlawka330Band2Box0201_10_valid⟩⟩,leaf_relativeHlawka330Band2Box0201_11_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0201_12_valid,leaf_relativeHlawka330Band2Box0201_13_valid⟩,⟨leaf_relativeHlawka330Band2Box0201_14_valid,leaf_relativeHlawka330Band2Box0201_15_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0201_16_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0201_17_valid,leaf_relativeHlawka330Band2Box0201_18_valid⟩,leaf_relativeHlawka330Band2Box0201_19_valid⟩,leaf_relativeHlawka330Band2Box0201_20_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0201 (p : ℝ) (hpa : (109/32 : ℝ)≤p) (hpb : p≤(273/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0201.orders model_relativeHlawka330Band2Box0201.signs := by
    simpa only [model_relativeHlawka330Band2Box0201,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0201.orders model_relativeHlawka330Band2Box0201.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0201.orders model_relativeHlawka330Band2Box0201.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0201.caps j).Valid (109/32 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0200_4_valid
    · exact cap_relativeHlawka330Band2Box0200_2_valid
    · exact cap_relativeHlawka330Band2Box0200_5_valid
    · exact cap_relativeHlawka330Band2Box0200_3_valid
    · exact cap_relativeHlawka330Band2Box0200_1_valid
    · exact cap_relativeHlawka330Band2Box0200_0_valid
    · exact cap_relativeHlawka330Band2Box0201_6_valid
    · exact cap_relativeHlawka330Band2Box0201_7_valid
    · exact cap_relativeHlawka330Band2Box0201_8_valid
    · exact cap_relativeHlawka330Band2Box0200_7_valid
    · exact cap_relativeHlawka330Band2Box0200_8_valid
    · exact cap_relativeHlawka330Band2Box0200_6_valid
  have hExtra : model_relativeHlawka330Band2Box0201.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0201.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0201,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0201.signs i (model_relativeHlawka330Band2Box0201.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0201 p (109/32 : ℝ) (273/80:ℚ) (273/193:ℚ) supportGridRelative273d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative273d80n128,support_relativeHlawka330Band2Box0201,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0201 valid_relativeHlawka330Band2Box0201
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (109/32 : ℝ)≤p) (hb : p≤(273/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (22943227/18530000 : ℝ) (3977563467/1853000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0200 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0201 p ha hb X h he ht

#print axioms solution
