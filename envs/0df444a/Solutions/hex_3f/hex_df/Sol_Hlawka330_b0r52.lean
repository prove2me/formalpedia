-- Prove2me | solution 1 for Hlawka330.b0r52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:30:33.510442+00:00
-- url     : https://prove2.me/submissions/cea44d1e-ca55-4d8e-9f74-765cae467f26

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

def gridExponentsRelative213d64n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111869155433, 10111869155436), (10224111424408, 10224111424411), (10336725166876, 10336725166879),
  (10449708762481, 10449708762484), (10563060610181, 10563060610184), (10676779127868, 10676779127871), (10790862752008, 10790862752011),
  (10905309937284, 10905309937287), (11020119156252, 11020119156255), (11135288899007, 11135288899010), (11250817672853, 11250817672856),
  (11366704001988, 11366704001991), (11482946427187, 11482946427190), (11599543505506, 11599543505509), (11716493809983, 11716493809986),
  (11833795929352, 11833795929355), (11951448467762, 11951448467765), (12069450044501, 12069450044504), (12187799293733, 12187799293736),
  (12306494864235, 12306494864238), (12425535419144, 12425535419147), (12544919635706, 12544919635709), (12664646205039, 12664646205042),
  (12784713831892, 12784713831895), (12905121234417, 12905121234420), (13025867143941, 13025867143944), (13146950304748, 13146950304751),
  (13268369473863, 13268369473866), (13390123420840, 13390123420843), (13512210927561, 13512210927564), (13634630788031, 13634630788034),
  (13757381808182, 13757381808185), (13880462805685, 13880462805688), (14003872609758, 14003872609761), (14127610060983, 14127610060986),
  (14251674011130, 14251674011133), (14376063322978, 14376063322981), (14500776870145, 14500776870148), (14625813536918, 14625813536921),
  (14751172218091, 14751172218094), (14876851818803, 14876851818806), (15002851254380, 15002851254383), (15129169450180, 15129169450183),
  (15255805341446, 15255805341449), (15382757873153, 15382757873156), (15510025999865, 15510025999868), (15637608685596, 15637608685599),
  (15765504903666, 15765504903669), (15893713636570, 15893713636573), (16022233875840, 16022233875843), (16151064621917, 16151064621920),
  (16280204884024, 16280204884027), (16409653680037, 16409653680040), (16539410036364, 16539410036367), (16669472987825, 16669472987828),
  (16799841577532, 16799841577535), (16930514856775, 16930514856778), (17061491884905, 17061491884908), (17192771729227, 17192771729230),
  (17324353464887, 17324353464890), (17456236174765, 17456236174768), (17588418949372, 17588418949375), (17720900886744, 17720900886747),
  (17853681092342, 17853681092345), (17986758678953, 17986758678956), (18120132766590, 18120132766593), (18253802482399, 18253802482402),
  (18387766960563, 18387766960566), (18522025342209, 18522025342212), (18656576775322, 18656576775325), (18791420414648, 18791420414651),
  (18926555421614, 18926555421617), (19061980964237, 19061980964240), (19197696217042, 19197696217045), (19333700360980, 19333700360983),
  (19469992583344, 19469992583347), (19606572077690, 19606572077693), (19743438043759, 19743438043762), (19880589687399, 19880589687402),
  (20018026220491, 20018026220494), (20155746860870, 20155746860873), (20293750832256, 20293750832259), (20432037364182, 20432037364185),
  (20570605691918, 20570605691921), (20709455056408, 20709455056411), (20848584704195, 20848584704198), (20987993887361, 20987993887364),
  (21127681863454, 21127681863457), (21267647895426, 21267647895429), (21407891251569, 21407891251572), (21548411205451, 21548411205454),
  (21689207035854, 21689207035857), (21830278026715, 21830278026718), (21971623467063, 21971623467066), (22113242650963, 22113242650966),
  (22255134877455, 22255134877458), (22397299450499, 22397299450502), (22539735678916, 22539735678919), (22682442876339, 22682442876342),
  (22825420361149, 22825420361152), (22968667456430, 22968667456433), (23112183489912, 23112183489915), (23255967793917, 23255967793920),
  (23400019705315, 23400019705318), (23544338565466, 23544338565469), (23688923720174, 23688923720177), (23833774519639, 23833774519642),
  (23978890318405, 23978890318408), (24124270475317, 24124270475320), (24269914353473, 24269914353476), (24415821320176, 24415821320179),
  (24561990746891, 24561990746894), (24708422009200, 24708422009203), (24855114486756, 24855114486759), (25002067563243, 25002067563246),
  (25149280626332, 25149280626335), (25296753067638, 25296753067641), (25444484282677, 25444484282680), (25592473670832, 25592473670835),
  (25740720635305, 25740720635308), (25889224583081, 25889224583084), (26037984924890, 26037984924893), (26187001075164, 26187001075167),
  (26336272452005, 26336272452008), (26485798477143, 26485798477146), (26635578575901, 26635578575904), (26785612177158, 26785612177161),
  (26935898713313, 26935898713316)
]

def supportGridRelative213d64n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative213d64n128[i.val]!⟩

theorem supportGridValidRelative213d64n128 : supportGridRelative213d64n128.Valid (213/149:ℚ) (213/149:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (133/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1158931039239/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1597519321507/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6158931039239/5000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6158931039239/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(133/40:ℚ)) ⟨6158931039239, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2783076279997/2000000000000 : ℝ) ^ (133/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2783076279997/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(133/40:ℚ)) ⟨2783076279997, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (133/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(176732719/146300000:ℚ),(645793089/292600000:ℚ),(22401/31250:ℚ),(1158931039239/5000000000000:ℚ),(1597519321507/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0520_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(47711/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_0_valid : cap_relativeHlawka330Band0Box0520_0.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_0) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(119493/50000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_1_valid : cap_relativeHlawka330Band0Box0520_1.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_1) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997609055889/10000000000000:ℚ),(23897/10000000:ℚ),(215131/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_2_valid : cap_relativeHlawka330Band0Box0520_2.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_2) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(991519039/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005889/10000000000000:ℚ),(47711/100000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_3_valid : cap_relativeHlawka330Band0Box0520_3.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_3) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(991519039/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(991519039/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997609055889/10000000000000:ℚ),(215131/50000000:ℚ),(23897/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_4_valid : cap_relativeHlawka330Band0Box0520_4.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_4) (p:=(133/40:ℚ)) (caps:=![⟨(991519039/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(991519039/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(238821/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_5_valid : cap_relativeHlawka330Band0Box0520_5.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_5) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(119493/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_6_valid : cap_relativeHlawka330Band0Box0520_6.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_6) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(238821/100000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_7_valid : cap_relativeHlawka330Band0Box0520_7.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_7) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(119493/50000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_8_valid : cap_relativeHlawka330Band0Box0520_8.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_8) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(298231/25000000:ℚ),(214851/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_9_valid : cap_relativeHlawka330Band0Box0520_9.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_9) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9936325119/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976130958947/10000000000000:ℚ),(214851/10000000:ℚ),(298231/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_10_valid : cap_relativeHlawka330Band0Box0520_10.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_10) (p:=(133/40:ℚ)) (caps:=![⟨(9936325119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9936325119/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0520_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000008947/10000000000000:ℚ),(298437/25000000:ℚ),(298437/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0520_11_valid : cap_relativeHlawka330Band0Box0520_11.Valid (133/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0520_11) (p:=(133/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9957504901/1000000000000:ℚ),(9957504901/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0520 : ChartReplay 128 66 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative213d64n128 (by decide) (213/149:ℚ) 12354479293124403975758690693078992394733613185336192653566791510869782215414070489655336591978186981120806685779476657462186222174399358147107708537199738839621500107456916612378153883323579836643662586783438401587973544700111716934931800338413512338409302216965741882708796969684924781151025399069713908379575951765309598747438243904747981130799025211197190316197064007453269129027954941864550390688195760582040092313747321541097685621626506111326275887904793348676382353772485003031275094681250654387630342484755694686107991834888104037124611331239249759232383609719687658397460713556563471771224387586550267670873818115080522098256203414632138434416353172138267781584175625667126003135196326084365952355573520016387065066125076176384872108552402321303086128433112944022959484444992492048091479965593635351764395702926441347439049883754569043247436344732537794698962024259876815301370843233665164833445943293992297053005421245077917290414368425557136699545606401886109762182933005430403380634856251739736249742594099700531428710654188259998318849464785916381866928428084532321856344936476960678303242812207847951848815036077463363568476561396474098933129212306488670282677613416727919311872597618871478821145473134853258634332702427546412895524369384409361935234922422036113811868751502821559495466072820619839804097888912141199961998860496005126118044344896623038837197243955935872916143565506991910185197346792036879488226237239140018708593513306286898568887310968759183434357956996527112252012221821573550704726557696065570826380581369838502367694835441403300245719148981738240918476419082102276196438893192531786159911149000782235814565060490173187826998588318927830017043021930783866798811887001330193 j.val
  caps := ![cap_relativeHlawka330Band0Box0520_0,cap_relativeHlawka330Band0Box0520_1,cap_relativeHlawka330Band0Box0520_2,cap_relativeHlawka330Band0Box0520_3,cap_relativeHlawka330Band0Box0520_4,cap_relativeHlawka330Band0Box0520_5,cap_relativeHlawka330Band0Box0520_6,cap_relativeHlawka330Band0Box0520_7,cap_relativeHlawka330Band0Box0520_8,cap_relativeHlawka330Band0Box0520_9,cap_relativeHlawka330Band0Box0520_10,cap_relativeHlawka330Band0Box0520_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0520_0 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3688244962966621892580360227372541158813383887005939210431216478542189321920391796621270531769964553883177603958628759735797310460337813406821207875349390856163779554514466555016392102610400856033052206612809019792404552795147010300920700956569731 (-621482324619950364832257/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_1 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3687968370602314349829028137147212675524633147499894360145445067510061469999490261837385629685395837259483370193935352045111326764907640908393559721761144882700723081589452649285404168603571760980921857762364422651770473052674690923489806460850434 (-621435724039994849347743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_2 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3688244520168788723044896433968567607279966803918600051457366520816601989041761669985817834766225283865167152122964018879287680624560730738840364950296300398142296281410651687422098518951030666330479732650452644651637230728439448468520269761417474 (-621482252924174119147743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_3 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3683896870570825307717169868059087757463715489534462586801979281494643085164734362209740742998883167287962345118876887775697768149555508792538657159077740242139316289280604124769247372842377951953984822429781826284966196001450974554149901510578433 (-620749664460797348377743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_4 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3688119781414417273023605470579176083586575516563391563229348307041962801411298854013585711429362499055392383855997898645977237619795297526927037157207745089959939617549302123321816013409522358280914270640485830983560217860624568190720658357031169 (-621461238930916407847743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_5 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3687048966018518676705314472568936899598389904967929160941232622986344682884548059622132039320254309877645830767082814225505019414114652067671709816343460394920463361150798316758288341593454209677509511122613261838038095631389323888354874311790722 (-310640400124306726757589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_6 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3686495312445138689391315884068442294867486467629483620769936054073870259744248108847836779421778834635632637794468735303176619874069852403877150645533963019644438334385657032783349224415528966522071942396199884894610427618020904597256367974322440 (-621187506274438197302589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_7 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3687379397389985105959196004713573474036793504307792404034317698249643761424101371102497399044659061696881463247596331919816334913621549938413972066437668618807388488828049687582024624674835974216733871941005384885487655392931534715500905122926720 (-621336476382264096277743/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_8 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3682303579778406461773825951402777495339822991713371747942956763913946906901573869302100446227528005631517344855746024915416010670454180854111853038474935268525112863049525241400041070322633018863950326793836899440948498098777875431955381436366976 (-620481183077094654162921/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_9 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3686751405874451587173660487409153737867684092627228367043452274732690134894966550391520931771764655728801607573098775883310852093830677582124488662998245861409486303052483197465884163628799454806648963121492557929746017892824649645784881300914304 (-621230658792634180652589/146300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_10 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3685994534142456432536125586112742841169373311818454235797832433169614508340537396989830744421490923155984252235821812236579754493121420374212730049805729265196506059315106098058616215691709684738131200241108633530735395016085477671094546387681408 (-310551556215740960942589/73150000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0520_11 : ReplayLeaf 66 12 := (decodeReplayLeaf 16 3687131925494959038038657814866595851600018527818748328643113504635834259611037325283193139389548609776864628683443399192927666166238116392306771845220028871649519318753241189191562323057777394424679772635763876732827323106069739229137879023423755 (-310647391098312301547589/73150000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0520 : ChartTree 66 12 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band0Box0520_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0520_1)
                  (.leaf leaf_relativeHlawka330Band0Box0520_2)))
              (.leaf leaf_relativeHlawka330Band0Box0520_3))
            (.leaf leaf_relativeHlawka330Band0Box0520_4))
          (.leaf leaf_relativeHlawka330Band0Box0520_5))
        (.leaf leaf_relativeHlawka330Band0Box0520_6))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0520_7)
            (.leaf leaf_relativeHlawka330Band0Box0520_8))
          (.leaf leaf_relativeHlawka330Band0Box0520_9))
        (.leaf leaf_relativeHlawka330Band0Box0520_10)))
    (.leaf leaf_relativeHlawka330Band0Box0520_11)

private def supportIndex_relativeHlawka330Band0Box0520 {n : ℕ} (start : ℕ) (h : start+n≤66)
    (j : Fin n) : Fin 66 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0520_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0520.support (supportIndex_relativeHlawka330Band0Box0520 0 (by decide) j)).witness).Valid supportGridRelative213d64n128 (213/149:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0520_through66 : ∀ j : Fin 2, ((model_relativeHlawka330Band0Box0520.support (supportIndex_relativeHlawka330Band0Box0520 64 (by decide) j)).witness).Valid supportGridRelative213d64n128 (213/149:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0520 : ∀ j, ((model_relativeHlawka330Band0Box0520.support j).witness).Valid supportGridRelative213d64n128 (213/149:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0520 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0520_through64 a
    rwa [hEq] at hValid
  by_cases ht66 : j.val<66
  · let a : Fin 2 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0520 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0520_through66 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0520_0_valid : leaf_relativeHlawka330Band0Box0520_0.Valid model_relativeHlawka330Band0Box0520 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0520_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_1_valid : leaf_relativeHlawka330Band0Box0520_1.Valid model_relativeHlawka330Band0Box0520 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0520_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_2_valid : leaf_relativeHlawka330Band0Box0520_2.Valid model_relativeHlawka330Band0Box0520 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0520_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_3_valid : leaf_relativeHlawka330Band0Box0520_3.Valid model_relativeHlawka330Band0Box0520 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0520_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_4_valid : leaf_relativeHlawka330Band0Box0520_4.Valid model_relativeHlawka330Band0Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0520_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_5_valid : leaf_relativeHlawka330Band0Box0520_5.Valid model_relativeHlawka330Band0Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0520_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_6_valid : leaf_relativeHlawka330Band0Box0520_6.Valid model_relativeHlawka330Band0Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0520_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_7_valid : leaf_relativeHlawka330Band0Box0520_7.Valid model_relativeHlawka330Band0Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0520_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_8_valid : leaf_relativeHlawka330Band0Box0520_8.Valid model_relativeHlawka330Band0Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0520_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_9_valid : leaf_relativeHlawka330Band0Box0520_9.Valid model_relativeHlawka330Band0Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0520_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_10_valid : leaf_relativeHlawka330Band0Box0520_10.Valid model_relativeHlawka330Band0Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0520_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0520_11_valid : leaf_relativeHlawka330Band0Box0520_11.Valid model_relativeHlawka330Band0Box0520 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0520) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band0Box0520_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0520 : tree_relativeHlawka330Band0Box0520.Valid model_relativeHlawka330Band0Box0520 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0520_0_valid,⟨leaf_relativeHlawka330Band0Box0520_1_valid,leaf_relativeHlawka330Band0Box0520_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0520_3_valid⟩,leaf_relativeHlawka330Band0Box0520_4_valid⟩,leaf_relativeHlawka330Band0Box0520_5_valid⟩,leaf_relativeHlawka330Band0Box0520_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0520_7_valid,leaf_relativeHlawka330Band0Box0520_8_valid⟩,leaf_relativeHlawka330Band0Box0520_9_valid⟩,leaf_relativeHlawka330Band0Box0520_10_valid⟩⟩,leaf_relativeHlawka330Band0Box0520_11_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0520 (p : ℝ) (hpa : (133/40 : ℝ)≤p) (hpb : p≤(213/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0520.orders model_relativeHlawka330Band0Box0520.signs := by
    simpa only [model_relativeHlawka330Band0Box0520,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0520.orders model_relativeHlawka330Band0Box0520.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0520.orders model_relativeHlawka330Band0Box0520.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0520.caps j).Valid (133/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0520_0_valid
    · exact cap_relativeHlawka330Band0Box0520_1_valid
    · exact cap_relativeHlawka330Band0Box0520_2_valid
    · exact cap_relativeHlawka330Band0Box0520_3_valid
    · exact cap_relativeHlawka330Band0Box0520_4_valid
    · exact cap_relativeHlawka330Band0Box0520_5_valid
    · exact cap_relativeHlawka330Band0Box0520_6_valid
    · exact cap_relativeHlawka330Band0Box0520_7_valid
    · exact cap_relativeHlawka330Band0Box0520_8_valid
    · exact cap_relativeHlawka330Band0Box0520_9_valid
    · exact cap_relativeHlawka330Band0Box0520_10_valid
    · exact cap_relativeHlawka330Band0Box0520_11_valid
  have hExtra : model_relativeHlawka330Band0Box0520.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0520.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0520,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0520.signs i (model_relativeHlawka330Band0Box0520.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0520 p (133/40 : ℝ) (213/64:ℚ) (213/149:ℚ) supportGridRelative213d64n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative213d64n128,support_relativeHlawka330Band0Box0520,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0520 valid_relativeHlawka330Band0Box0520
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (133/40 : ℝ)≤p) (hb : p≤(213/64 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (176732719/146300000 : ℝ) (645793089/292600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0520 p ha hb X h he ht

#print axioms solution
