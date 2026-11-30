-- Prove2me | solution 1 for Hlawka330.b3r64
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:48:37.774294+00:00
-- url     : https://prove2.me/submissions/dc8533b2-c255-40c3-82bb-229ce7303d21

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

def gridExponentsRelative223d64n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219830079723, 10219830079726), (10441025734979, 10441025734982), (10663574564763, 10663574564766),
  (10887464464675, 10887464464678), (11112683615553, 11112683615556), (11339220472701, 11339220472704), (11567063755678, 11567063755681),
  (11796202438596, 11796202438599), (12026625740915, 12026625740918), (12258323118682, 12258323118685), (12491284256208, 12491284256211),
  (12725499058137, 12725499058140), (12960957641894, 12960957641897), (13197650330493, 13197650330496), (13435567645663, 13435567645666),
  (13674700301307, 13674700301310), (13915039197237, 13915039197240), (14156575413202, 14156575413205), (14399300203173, 14399300203176),
  (14643204989875, 14643204989878), (14888281359558, 14888281359561), (15134521056986, 15134521056989), (15381915980636, 15381915980639),
  (15630458178103, 15630458178106), (15880139841681, 15880139841684), (16130953304137, 16130953304140), (16382891034642, 16382891034645),
  (16635945634869, 16635945634872), (16890109835249, 16890109835252), (17145376491359, 17145376491362), (17401738580461, 17401738580464),
  (17659189198166, 17659189198169), (17917721555227, 17917721555230), (18177328974444, 18177328974447), (18438004887694, 18438004887697),
  (18699742833059, 18699742833062), (18962536452062, 18962536452065), (19226379487004, 19226379487007), (19491265778387, 19491265778390),
  (19757189262440, 19757189262443), (20024143968717, 20024143968720), (20292124017785, 20292124017788), (20561123618993, 20561123618996),
  (20831137068307, 20831137068310), (21102158746228, 21102158746231), (21374183115770, 21374183115773), (21647204720509, 21647204720512),
  (21921218182697, 21921218182700), (22196218201428, 22196218201431), (22472199550875, 22472199550878), (22749157078570, 22749157078573),
  (23027085703750, 23027085703753), (23305980415744, 23305980415747), (23585836272416, 23585836272419), (23866648398654, 23866648398657),
  (24148411984903, 24148411984906), (24431122285745, 24431122285748), (24714774618521, 24714774618524), (24999364361987, 24999364361990),
  (25284886955022, 25284886955025), (25571337895362, 25571337895365), (25858712738377, 25858712738380), (26147007095878, 26147007095881),
  (26436216634964, 26436216634967)
]

def supportGridRelative223d64n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative223d64n64[i.val]!⟩

theorem supportGridValidRelative223d64n64 : supportGridRelative223d64n64.Valid (223/159:ℚ) (223/159:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (557/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (137696633399/625000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (301478895041/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (762696633399/625000000000 : ℝ) ^ (557/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(762696633399/625000000000:ℚ)) (y:=(2:ℚ)) (p:=(557/160:ℚ)) ⟨762696633399, 625000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13710540609589/10000000000000 : ℝ) ^ (557/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13710540609589/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(557/160:ℚ)) ⟨13710540609589, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (557/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(4864458283/3843300000:ℚ),(6735311427/3202750000:ℚ),(727283/1000000:ℚ),(137696633399/625000000000:ℚ),(301478895041/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0640_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(82477/50000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_0_valid : cap_relativeHlawka330Band3Box0640_0.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_0) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001719/10000000000000:ℚ),(7387/25000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_1_valid : cap_relativeHlawka330Band3Box0640_1.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_1) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(128584111/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(128584111/2000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9998307432969/10000000000000:ℚ),(300359/100000000:ℚ),(82473/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_2_valid : cap_relativeHlawka330Band3Box0640_2.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_2) (p:=(557/160:ℚ)) (caps:=![⟨(128584111/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(128584111/2000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(164869/100000000:ℚ),(334483/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_3_valid : cap_relativeHlawka330Band3Box0640_3.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_3) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981156734587/10000000000000:ℚ),(334483/20000000:ℚ),(164869/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_4_valid : cap_relativeHlawka330Band3Box0640_4.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_4) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(82477/50000000:ℚ),(229671/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_5_valid : cap_relativeHlawka330Band3Box0640_5.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_5) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(229671/25000000:ℚ),(82477/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_6_valid : cap_relativeHlawka330Band3Box0640_6.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_6) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2495289185537/2500000000000:ℚ),(334483/20000000:ℚ),(114777/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_7_valid : cap_relativeHlawka330Band3Box0640_7.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_7) (p:=(557/160:ℚ)) (caps:=![⟨(7179893177/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7179893177/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000009587/10000000000000:ℚ),(229671/25000000:ℚ),(229671/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_8_valid : cap_relativeHlawka330Band3Box0640_8.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_8) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0640_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2495289185537/2500000000000:ℚ),(114777/12500000:ℚ),(334483/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0640_9_valid : cap_relativeHlawka330Band3Box0640_9.Valid (557/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0640_9) (p:=(557/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(7179893177/10000000000000:ℚ)⟩,⟨(80182326867/10000000000000:ℚ),(80182326867/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0640 : ChartReplay 64 73 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative223d64n64 (by decide) (223/159:ℚ) 200411103026553228321928443295468796838277341415354405004622455921056233384823921883948003661454507170083115342293995682062160592557039074205901989793340474566025493925800409744291499779055574367721156500859386717292665898780850816497182501291153572257865607880143780993001129669837650971823556637274953556591947757062945801359623670841100970932712095707097759737111277295705511056320395281666683799369368083777607904898797638064015604100937968983038751636200476597075495732690243223313855796152877424800060452502780156873682761875217907328343970795864904321482383869657386161366994004136679836241880337561287054058051668184543521775400617575039151131490023806202233878061599486493039705407312991119545654729593589832449343710752351644289008863850608347114835557464752521721346141797844185039890334311607946912188140971975606707535903653380550273146187506227055697459487909688905247389518681094145382784628983878442918090434980357221166970717317340945538260560621201158937243520524260221623654830362567482495847120758608405613894790804202909970688160068474004513626592482017053767548420208419973698226369100447351806801536557067167945892325365109945596192302260580841890985851749571548886992789166761989029769013023001951188076307016750093401018182218092651867209369553583805388439976139150297100724545613404595162181020746616005954052744597859832657217487584048773833784259277295241740991623192145400728405960485911463934907599626343880018708940152753675458955401361100026384631394099344495768837360456409147030472212641713103813954762791351893625152405337220328947049714750256477649287759431681922416179541511836729843520618227758523849272431250723881832975582069171683424059783609080429354052340971539945412021808957673048524455157111853532557679424584664518308927199017715527532879901449418027874132796744258102935325578593445799710062287927001670490499375537349360907796632813059717305 j.val
  caps := ![cap_relativeHlawka330Band3Box0640_0,cap_relativeHlawka330Band3Box0640_1,cap_relativeHlawka330Band3Box0640_2,cap_relativeHlawka330Band3Box0640_3,cap_relativeHlawka330Band3Box0640_4,cap_relativeHlawka330Band3Box0640_5,cap_relativeHlawka330Band3Box0640_6,cap_relativeHlawka330Band3Box0640_7,cap_relativeHlawka330Band3Box0640_8,cap_relativeHlawka330Band3Box0640_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0640_0 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3987271731599011678417286852030512880437992855257436075297749532175020264106134135524972230623108100747718261283692390656515763877753075282526415756498986123031293702219500366082517422954272452111839752753679751066645471212359990597720001855512832 (-588333480462367607547/128110000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_1 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3987442312952608441387894353400765427631349726050276102690805228351778535103640064173565807596616267903913355721762202616255923656499175702335420392280617005758625753645227379399868133057574492103417100436725607907023714674891731272025690596159617 (-2941793263321244204527361/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_2 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988754114557620792431790670874531992515004934008511725044660151609668118595647047420305113820305199087373031989935079144698967243075976195551599087518707795901117051636935680214411386170718977780657345122358209505060807290089998628388964291469570 (-2942761101385041646044809/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_3 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3984268963208911196531819664434270453080169909846296867505520366796623713577151390508494645017708690351758183010546304909111588719119993637126304122557410148070484542931799582057730919892856143377750565817432311834699541644006796072377659130536192 (-734863012786577996771817/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_4 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988814777860801105988095755801199324045788818378799551223088754844196197535141477966699335819131061240482916396357258401542465451950027648426499168337542092582833294229818613702472624540094010663625061030075730906587980590396247441416088041447680 (-735701442318441779739433/160137500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_5 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988638700604682712139623459894188073486366589342319629212630765817438172018345403639262415413482816616769942990798211287460322843583688090657142207215612934763819415916683125547851854922135033187986461561038492690940878931025929653490164154241154 (-2942675892183962869589721/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_6 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988343640966027780328280556547830118624694964364609124048216398426944512473705933451203203470421792470983614780801041677959528683687207007846757902449521238310446490431606020940214251348637007272060316799429297594105351669886094008926765982310661 (-2942458198523695746369907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_7 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988501876074152106265517632289283406911442893329982366861602730148139645059056061391766319702435901845317110829848185512104411407694274900346871990328925581379518240208826786887492834421517650096237516672606909734729646235903129695011369581449344 (-2942574967496446442114067/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_8 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3984772242017004711567252554938056052284304576270371101123384098618804551403234324432620812945798977409477173106255604845951233156839543475341936766000423912549993259637977989176015584971707837616008760616149616584444614488001086317700312913010816 (-2939823395136165231698789/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_9 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988502865857544124954286796684412929078191358293859515877926160307487076674041982011099188375389750606030693564666726266306634888044105326060257198373901238494892377649873073778824634838237101863183001885989386214231758259173398385020257176354944 (-2942575692469252236824907/640550000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_10 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988188844052846100300495358913246058890147979544837044108086301182598137808710840068152992931292120360487916622563202865261138308966866251611079136364448384195425759835942938374163705898750585052846967968621898624289622313233504559917794711048320 (-588468807203624747185267/128110000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0640_11 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3988368672067082740254832561067081061253943918724357531740235564459387450365915258500963311838051670433780127417454031514740116470237013583699912292418719966560338186686260455583299385332652397205516908256677094362732010332732188004923477138497800 (-2942476700711302250084907/640550000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0640 : ChartTree 73 10 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0640_0)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band3Box0640_1)
                  (.leaf leaf_relativeHlawka330Band3Box0640_2)))
              (.leaf leaf_relativeHlawka330Band3Box0640_3))
            (.leaf leaf_relativeHlawka330Band3Box0640_4))
          (.leaf leaf_relativeHlawka330Band3Box0640_5))
        (.leaf leaf_relativeHlawka330Band3Box0640_6))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0640_7)
            (.leaf leaf_relativeHlawka330Band3Box0640_8))
          (.leaf leaf_relativeHlawka330Band3Box0640_9))
        (.leaf leaf_relativeHlawka330Band3Box0640_10)))
    (.leaf leaf_relativeHlawka330Band3Box0640_11)

private def supportIndex_relativeHlawka330Band3Box0640 {n : ℕ} (start : ℕ) (h : start+n≤73)
    (j : Fin n) : Fin 73 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0640_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0640.support (supportIndex_relativeHlawka330Band3Box0640 0 (by decide) j)).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0640_through73 : ∀ j : Fin 9, ((model_relativeHlawka330Band3Box0640.support (supportIndex_relativeHlawka330Band3Box0640 64 (by decide) j)).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0640 : ∀ j, ((model_relativeHlawka330Band3Box0640.support j).witness).Valid supportGridRelative223d64n64 (223/159:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0640 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0640_through64 a
    rwa [hEq] at hValid
  by_cases ht73 : j.val<73
  · let a : Fin 9 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0640 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0640_through73 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0640_0_valid : leaf_relativeHlawka330Band3Box0640_0.Valid model_relativeHlawka330Band3Box0640 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0640_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_1_valid : leaf_relativeHlawka330Band3Box0640_1.Valid model_relativeHlawka330Band3Box0640 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0640_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_2_valid : leaf_relativeHlawka330Band3Box0640_2.Valid model_relativeHlawka330Band3Box0640 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0640_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_3_valid : leaf_relativeHlawka330Band3Box0640_3.Valid model_relativeHlawka330Band3Box0640 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0640_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_4_valid : leaf_relativeHlawka330Band3Box0640_4.Valid model_relativeHlawka330Band3Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0640_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_5_valid : leaf_relativeHlawka330Band3Box0640_5.Valid model_relativeHlawka330Band3Box0640 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0640_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_6_valid : leaf_relativeHlawka330Band3Box0640_6.Valid model_relativeHlawka330Band3Box0640 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0640_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_7_valid : leaf_relativeHlawka330Band3Box0640_7.Valid model_relativeHlawka330Band3Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0640_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_8_valid : leaf_relativeHlawka330Band3Box0640_8.Valid model_relativeHlawka330Band3Box0640 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0640_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_9_valid : leaf_relativeHlawka330Band3Box0640_9.Valid model_relativeHlawka330Band3Box0640 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0640_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_10_valid : leaf_relativeHlawka330Band3Box0640_10.Valid model_relativeHlawka330Band3Box0640 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0640_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0640_11_valid : leaf_relativeHlawka330Band3Box0640_11.Valid model_relativeHlawka330Band3Box0640 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0640) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0640_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0640 : tree_relativeHlawka330Band3Box0640.Valid model_relativeHlawka330Band3Box0640 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0640_0_valid,⟨leaf_relativeHlawka330Band3Box0640_1_valid,leaf_relativeHlawka330Band3Box0640_2_valid⟩⟩,leaf_relativeHlawka330Band3Box0640_3_valid⟩,leaf_relativeHlawka330Band3Box0640_4_valid⟩,leaf_relativeHlawka330Band3Box0640_5_valid⟩,leaf_relativeHlawka330Band3Box0640_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0640_7_valid,leaf_relativeHlawka330Band3Box0640_8_valid⟩,leaf_relativeHlawka330Band3Box0640_9_valid⟩,leaf_relativeHlawka330Band3Box0640_10_valid⟩⟩,leaf_relativeHlawka330Band3Box0640_11_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0640 (p : ℝ) (hpa : (557/160 : ℝ)≤p) (hpb : p≤(223/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0640.orders model_relativeHlawka330Band3Box0640.signs := by
    simpa only [model_relativeHlawka330Band3Box0640,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0640.orders model_relativeHlawka330Band3Box0640.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0640.orders model_relativeHlawka330Band3Box0640.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0640.caps j).Valid (557/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0640_0_valid
    · exact cap_relativeHlawka330Band3Box0640_1_valid
    · exact cap_relativeHlawka330Band3Box0640_2_valid
    · exact cap_relativeHlawka330Band3Box0640_3_valid
    · exact cap_relativeHlawka330Band3Box0640_4_valid
    · exact cap_relativeHlawka330Band3Box0640_5_valid
    · exact cap_relativeHlawka330Band3Box0640_6_valid
    · exact cap_relativeHlawka330Band3Box0640_7_valid
    · exact cap_relativeHlawka330Band3Box0640_8_valid
    · exact cap_relativeHlawka330Band3Box0640_9_valid
  have hExtra : model_relativeHlawka330Band3Box0640.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0640.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0640,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0640.signs i (model_relativeHlawka330Band3Box0640.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0640 p (557/160 : ℝ) (223/64:ℚ) (223/159:ℚ) supportGridRelative223d64n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative223d64n64,support_relativeHlawka330Band3Box0640,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0640 valid_relativeHlawka330Band3Box0640
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (557/160 : ℝ)≤p) (hb : p≤(223/64 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (4864458283/3843300000 : ℝ) (6735311427/3202750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0640 p ha hb X h he ht

#print axioms solution
