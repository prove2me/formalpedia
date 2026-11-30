-- Prove2me | solution 1 for Hlawka330.b0r38
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:13:01.251282+00:00
-- url     : https://prove2.me/submissions/d14d2db3-fdbb-43a5-ad23-51b50dfd18c7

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

def gridExponentsRelative133d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111914586429, 10111914586432), (10224202940460, 10224202940463), (10336863420827, 10336863420830),
  (10449894405970, 10449894405973), (10563294293641, 10563294293644), (10677061500541, 10677061500544), (10791194461948, 10791194461951),
  (10905691631365, 10905691631368), (11020551480177, 11020551480180), (11135772497313, 11135772497316), (11251353188919, 11251353188922),
  (11367292078040, 11367292078043), (11483587704308, 11483587704311), (11600238623640, 11600238623643), (11717243407945, 11717243407948),
  (11834600644831, 11834600644834), (11952308937329, 11952308937332), (12070366903616, 12070366903619), (12188773176753, 12188773176756),
  (12307526404417, 12307526404420), (12426625248654, 12426625248657), (12546068385626, 12546068385629), (12665854505370, 12665854505373),
  (12785982311563, 12785982311566), (12906450521290, 12906450521293), (13027257864818, 13027257864821), (13148403085376, 13148403085379),
  (13269884938942, 13269884938945), (13391702194027, 13391702194030), (13513853631476, 13513853631479), (13636338044264, 13636338044267),
  (13759154237298, 13759154237301), (13882301027231, 13882301027234), (14005777242265, 14005777242268), (14129581721978, 14129581721981),
  (14253713317137, 14253713317140), (14378170889524, 14378170889527), (14502953311765, 14502953311768), (14628059467165, 14628059467168),
  (14753488249535, 14753488249538), (14879238563041, 14879238563044), (15005309322039, 15005309322042), (15131699450924, 15131699450927),
  (15258407883980, 15258407883983), (15385433565227, 15385433565230), (15512775448284, 15512775448287), (15640432496219, 15640432496222),
  (15768403681415, 15768403681418), (15896687985434, 15896687985437), (16025284398879, 16025284398882), (16154191921269, 16154191921272),
  (16283409560908, 16283409560911), (16412936334759, 16412936334762), (16542771268320, 16542771268323), (16672913395509, 16672913395512),
  (16803361758538, 16803361758541), (16934115407803, 16934115407806), (17065173401764, 17065173401767), (17196534806842, 17196534806845),
  (17328198697302, 17328198697305), (17460164155148, 17460164155151), (17592430270018, 17592430270021), (17724996139084, 17724996139087),
  (17857860866941, 17857860866944), (17991023565519, 17991023565522), (18124483353978, 18124483353981), (18258239358613, 18258239358616),
  (18392290712761, 18392290712764), (18526636556710, 18526636556713), (18661276037606, 18661276037609), (18796208309363, 18796208309366),
  (18931432532579, 18931432532582), (19066947874447, 19066947874450), (19202753508671, 19202753508674), (19338848615386, 19338848615389),
  (19475232381071, 19475232381074), (19611903998475, 19611903998478), (19748862666534, 19748862666537), (19886107590295, 19886107590298),
  (20023637980843, 20023637980846), (20161453055219, 20161453055222), (20299552036355, 20299552036358), (20437934152996, 20437934152999),
  (20576598639634, 20576598639637), (20715544736432, 20715544736435), (20854771689161, 20854771689164), (20994278749131, 20994278749134),
  (21134065173123, 21134065173126), (21274130223327, 21274130223330), (21414473167273, 21414473167276), (21555093277775, 21555093277778),
  (21695989832861, 21695989832864), (21837162115719, 21837162115722), (21978609414632, 21978609414635), (22120331022923, 22120331022926),
  (22262326238893, 22262326238896), (22404594365766, 22404594365769), (22547134711633, 22547134711636), (22689946589395, 22689946589398),
  (22833029316709, 22833029316712), (22976382215937, 22976382215940), (23120004614088, 23120004614091), (23263895842772, 23263895842775),
  (23408055238142, 23408055238145), (23552482140851, 23552482140854), (23697175895997, 23697175896000), (23842135853076, 23842135853079),
  (23987361365932, 23987361365935), (24132851792714, 24132851792717), (24278606495825, 24278606495828), (24424624841878, 24424624841881),
  (24570906201649, 24570906201652), (24717449950036, 24717449950039), (24864255466011, 24864255466014), (25011322132578, 25011322132581),
  (25158649336732, 25158649336735), (25306236469414, 25306236469417), (25454082925473, 25454082925476), (25602188103622, 25602188103625),
  (25750551406400, 25750551406403), (25899172240129, 25899172240132), (26048050014880, 26048050014883), (26197184144430, 26197184144433),
  (26346574046228, 26346574046231), (26496219141353, 26496219141356), (26646118854479, 26646118854482), (26796272613842, 26796272613845),
  (26946679851197, 26946679851200)
]

def supportGridRelative133d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative133d40n128[i.val]!⟩

theorem supportGridValidRelative133d40n128 : supportGridRelative133d40n128.Valid (133/93:ℚ) (133/93:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (53/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (581888969909/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1605186443587/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3081888969909/2500000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3081888969909/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(53/16:ℚ)) ⟨3081888969909, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13932742323223/10000000000000 : ℝ) ^ (53/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13932742323223/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(53/16:ℚ)) ⟨13932742323223, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (53/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(70169279/58300000:ℚ),(258358449/116600000:ℚ),(22401/31250:ℚ),(581888969909/2500000000000:ℚ),(1605186443587/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0380_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_0_valid : cap_relativeHlawka330Band0Box0380_0.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_0) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(61507/25000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_1_valid : cap_relativeHlawka330Band0Box0380_1.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_1) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975676796137/10000000000000:ℚ),(109603/5000000:ℚ),(61507/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_2_valid : cap_relativeHlawka330Band0Box0380_2.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_2) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(246203/100000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_3_valid : cap_relativeHlawka330Band0Box0380_3.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_3) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(1218269/100000000:ℚ),(109603/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_4_valid : cap_relativeHlawka330Band0Box0380_4.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_4) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004569/10000000000000:ℚ),(304783/25000000:ℚ),(246203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_5_valid : cap_relativeHlawka330Band0Box0380_5.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_5) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487847542969/2500000000000:ℚ),(2190509/100000000:ℚ),(2190509/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_6_valid : cap_relativeHlawka330Band0Box0380_6.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_6) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(10197986157/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9975676792069/10000000000000:ℚ),(109603/5000000:ℚ),(1218269/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_7_valid : cap_relativeHlawka330Band0Box0380_7.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_7) (p:=(53/16:ℚ)) (caps:=![⟨(10197986157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10197986157/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0380_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(304783/25000000:ℚ),(304783/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0380_8_valid : cap_relativeHlawka330Band0Box0380_8.Valid (53/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0380_8) (p:=(53/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1583056097/156250000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1583056097/156250000000:ℚ),(1583056097/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0380 : ChartReplay 128 113 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 729047011971485336499646842164611203131072028256750378584412797471560112512934304161683803084423199019608763986931453757973496526539787170721004589155219779328403898742893426800690283344684201486265214752457711432713067243987971106185213754296740173059373240743507440652378482825899007213681105517967650504918283846760604777620520076744835473081872088101706738978739641328587256615993585965540476780683274860614036993792873739640071412260577880294038766189793753733107040095095398676395755882069607791586141832537504877818905895798212446048445668190847996240479663158791643280359293217181089986267377249607272033933294880982044810221456960434476311986105721105041273110181752730366883894094289977407427793143706712610361014265478534778452066135314631908230507271646997090732387578353135428113424098806092609948700441080666553834696407479898705093989306651533061272387249772987962774634907547381665202269527176393277909891310299471533995330079844990318305583844910584309099424395336072581087080269624809526663352900904843512980813794553164403639450042883072781678400132088969022745921050921309741256477336411834499890875497774935528222245629374815177003208902194828968372600057902048319263296214076393816464034076976829970778841965710267243144249519107267293453896562935117168155199304341835468452349246524680984102792520145167434776146933354085685840919625118972569966732457977300705515684981072694913995457179199803140868570894132207256032254051466697406103580968493301641209411125570698091013554359076070761030339507067156166659853015112755170281556514892299594870480768338397617221781943211190572442011575900381218890259326022688786450811344881498343831218104234978665981717411762365062048775102823244692918517211500426319346219077047534830322366143806686180477583153663956866897509292514972277432425034603064568157386567727175089772619081017941310415428999357999459098805264235132664752373623768180561806892144514489936520203810018134845478697035195563320802793959079843521245129389346415042529270337061839858238795486786781670399595878740576477366140265495211063556750521229897896117691537683910014065073517539138329636816584278778195575929888869350003739876121247258640429011834667653009089748263175259019302609819493009455962677029514092962067783278342940956394167440624932571869585948494521424871229305738728499850059581465156527913426993781161299308228227912237565600268808664340350254859813572826470022025373384891745102359921155011794076469979593500477015785177355656695742358175799348764887007914374856866480309396048950390316377445727204974417181693705309679170622490787319444413880942974403513135967642516730316323311797505372099266532822773469962718389724409481307687464642731154049573083205044305171747324168620833861421683529991134044172854863304069244463368122115293378526191290462985889278624483860553210081728917591808726777493149720704994638883716181767175349487825396915955730619179499518259754662697824 j.val
  caps := ![cap_relativeHlawka330Band0Box0380_0,cap_relativeHlawka330Band0Box0380_1,cap_relativeHlawka330Band0Box0380_2,cap_relativeHlawka330Band0Box0380_3,cap_relativeHlawka330Band0Box0380_4,cap_relativeHlawka330Band0Box0380_5,cap_relativeHlawka330Band0Box0380_6,cap_relativeHlawka330Band0Box0380_7,cap_relativeHlawka330Band0Box0380_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0380_0 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663935987037479865479355748165243088130389563410327522919770764066628521064697828049427258153166964976077136282165167406355750883152372185196809364211786179688646857883622872190021038587871446329117031466161140824452643384855167061096497489875200 (-1230130361578019814052389/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_1 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663907700070002809741861379855622498411759851982906829565286800662905011488245927756262204504894427010199491256179543539085207031500540427440332299897302331574095860067075569193435495660577526437245642777167402483243693981228291040545852541812865 (-615060425558470030552389/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_2 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663636343138902522434906092003687049681053641813009835251962339323543721527972208653385921181511956455899421400748332949204155156067601677257882385740769659147931311495859169416288478940690399647996382478705739907454371178584793114834659723940096 (-6150148725789740487/1457500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_3 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663635796153343292757642310287404081478566228382090928225305079486811750175036032914800571171362611370700776916719714281886558389824778771845796716345953391292890753213360623897955345772979225767990005298086167356866989783429096070169926352363649 (-1230029573585652947235003/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_4 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663569636947642243088934980052323578807892672274723317246745698879033325359292517148248775564193673912515169141157503052028971228404313537041247418189283979350928574482949815186533180022144634587262806613827694681089510294363547941014183148503169 (-615003675212762879722611/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_5 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663251265305403583849232629872762947660161438452438812512590207590550969730454010390697775881499800738421955621296131825544727048171544668347535800137486645041279740387280595902894151023319445652115269266812683779384246144649366712153517479805057 (-4919601885297362181/1166000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_6 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663399810955054850871021340831127608390063501928386950169896998403333836847740424744218363594636622265802832215521132869836668810732403698673831649584046638453291179814437828292102389628037255340677430145427403983618743722253959241845190186492035 (-1229950355303678284297611/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_7 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663399472344947364913434027724400291802279436088841059728455551687280211701730461912737911980146545393963494440026635032397363258232417512621913994178359540348663106754835992834480102188607280025370202807832368962319703078929445566294168742346881 (-1229950227358770421410111/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_8 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3665174544671455716512264907003176235001119141917328801453417453638677180138030744175693299598647539286097481737150907481510924515135648248848562570063117893804809179216479989091964599625619080388988221420594392150034000576793874818660725640630401 (-1230546182289433869472719/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_9 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663916842542916747073831140604177577197127440652322073776023264885658950516702848043908478570065056319567108467833457480308876891126760787848828078873737964423852147194335947088495452477335603320910122762814332229658372414611993940022297370652803 (-76882746260440481285163/18218750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_10 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663766265232618052164335190633143542678031625755081346152737608636524844530157696071339465552843833096745265342040191123800855740299179367825016783534622481343798895561639305653153861171791135419295443608166541422805102052581994726680350246428803 (-246014672446306040374479/58300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_11 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3663382567886482609676560696201620547615858833233995033725501952859002276217485892872618652465209016989561712930715507059294750651489113304115596440209735356761737815591167569653332377513148310232033002559366850341284292476547020350997710620242051 (-1229944543246308426817617/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_12 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3664162022307981992638619673822314321119626202521704971626665612047953979017383597188278683456878817470137837136099401146581637520524960674878149122437731162679573206899458502927571471210379737543105267275535527383802059930668282551895105437143302 (-307551565288258393869711/72875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_13 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3664027906658314442321601745169552405262854249189149503128474600999604701380798804708842871617059788251711614846200212074511039174712966498680544128483099807984265437551328548785412190289761498789038025363835561662980268437913158745797993204781318 (-38442538181670136908981/9109375000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_14 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3664209193300708075209102581514070997287748968611603271339969502498129850821576952137270744678183310454288116820354084186579043412709214308964695999065727666380040035651790728942337397059077272422476939654259253646076981021861343087010151238177030 (-307555518753755633583441/72875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_15 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3665253857577503710307268446867793163551365880805742494818878812354305669599602023340686216224589977449771904352208052451084683724973335933178672310811605415640317978977740512650167956645646936454254932412727091635472052285662426184454698047627395 (-49222913928348322931709/11660000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_16 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3664297492398081326027735745125743355458708564588164791486742470294930050351858344738814212809305782232827487689063882364715589608122390327262089554108173205154367740220130346971698691866284940369617861763541476760780789354447224209616144861204742 (-1230251739516632446318767/291500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_17 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3664161787885599810829481526010811750444860106051547051239935001912641378258980356839129912757799826313785678364009472180341045394282074636912545407947239295898592435634622731817054969662756072194582928891910843173757334985524334460852749497241862 (-615103078170129693311979/145750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0380_18 : ReplayLeaf 113 9 := (decodeReplayLeaf 16 3662535808194300584527612125597472632886874602464652958837060768204973151230487116839057546447744000109302976575271712158107252340472103391814956121715411729987677839738790354915041155638758719642822650325044347677449779592210059535932633666261256 (-122966027776829643867333/29150000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0380 : ChartTree 113 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0380_0)
              (.leaf leaf_relativeHlawka330Band0Box0380_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0380_2)
              (.leaf leaf_relativeHlawka330Band0Box0380_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0380_4)
            (.leaf leaf_relativeHlawka330Band0Box0380_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0380_6)
            (.leaf leaf_relativeHlawka330Band0Box0380_7))
          (.leaf leaf_relativeHlawka330Band0Box0380_8)))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0380_9)
              (.leaf leaf_relativeHlawka330Band0Box0380_10))
            (.leaf leaf_relativeHlawka330Band0Box0380_11))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0380_12)
              (.leaf leaf_relativeHlawka330Band0Box0380_13))
            (.leaf leaf_relativeHlawka330Band0Box0380_14)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0380_15)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0380_16)
            (.leaf leaf_relativeHlawka330Band0Box0380_17)))))
    (.leaf leaf_relativeHlawka330Band0Box0380_18)

private def supportIndex_relativeHlawka330Band0Box0380 {n : ℕ} (start : ℕ) (h : start+n≤113)
    (j : Fin n) : Fin 113 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0380_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0380.support (supportIndex_relativeHlawka330Band0Box0380 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0380_through113 : ∀ j : Fin 49, ((model_relativeHlawka330Band0Box0380.support (supportIndex_relativeHlawka330Band0Box0380 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0380 : ∀ j, ((model_relativeHlawka330Band0Box0380.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0380 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0380_through64 a
    rwa [hEq] at hValid
  by_cases ht113 : j.val<113
  · let a : Fin 49 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0380 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0380_through113 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0380_0_valid : leaf_relativeHlawka330Band0Box0380_0.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0380_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_1_valid : leaf_relativeHlawka330Band0Box0380_1.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0380_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_2_valid : leaf_relativeHlawka330Band0Box0380_2.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0380_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_3_valid : leaf_relativeHlawka330Band0Box0380_3.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0380_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_4_valid : leaf_relativeHlawka330Band0Box0380_4.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0380_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_5_valid : leaf_relativeHlawka330Band0Box0380_5.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0380_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_6_valid : leaf_relativeHlawka330Band0Box0380_6.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0380_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_7_valid : leaf_relativeHlawka330Band0Box0380_7.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0380_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_8_valid : leaf_relativeHlawka330Band0Box0380_8.Valid model_relativeHlawka330Band0Box0380 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0380_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_9_valid : leaf_relativeHlawka330Band0Box0380_9.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0380_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_10_valid : leaf_relativeHlawka330Band0Box0380_10.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0380_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_11_valid : leaf_relativeHlawka330Band0Box0380_11.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0380_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_12_valid : leaf_relativeHlawka330Band0Box0380_12.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0380_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_13_valid : leaf_relativeHlawka330Band0Box0380_13.Valid model_relativeHlawka330Band0Box0380 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0380_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_14_valid : leaf_relativeHlawka330Band0Box0380_14.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka330Band0Box0380_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_15_valid : leaf_relativeHlawka330Band0Box0380_15.Valid model_relativeHlawka330Band0Box0380 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band0Box0380_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_16_valid : leaf_relativeHlawka330Band0Box0380_16.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0380_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_17_valid : leaf_relativeHlawka330Band0Box0380_17.Valid model_relativeHlawka330Band0Box0380 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band0Box0380_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0380_18_valid : leaf_relativeHlawka330Band0Box0380_18.Valid model_relativeHlawka330Band0Box0380 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0380) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0380_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0380 : tree_relativeHlawka330Band0Box0380.Valid model_relativeHlawka330Band0Box0380 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0380_0_valid,leaf_relativeHlawka330Band0Box0380_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0380_2_valid,leaf_relativeHlawka330Band0Box0380_3_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0380_4_valid,leaf_relativeHlawka330Band0Box0380_5_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0380_6_valid,leaf_relativeHlawka330Band0Box0380_7_valid⟩,leaf_relativeHlawka330Band0Box0380_8_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0380_9_valid,leaf_relativeHlawka330Band0Box0380_10_valid⟩,leaf_relativeHlawka330Band0Box0380_11_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0380_12_valid,leaf_relativeHlawka330Band0Box0380_13_valid⟩,leaf_relativeHlawka330Band0Box0380_14_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0380_15_valid,⟨leaf_relativeHlawka330Band0Box0380_16_valid,leaf_relativeHlawka330Band0Box0380_17_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0380_18_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0380 (p : ℝ) (hpa : (53/16 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0380.orders model_relativeHlawka330Band0Box0380.signs := by
    simpa only [model_relativeHlawka330Band0Box0380,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0380.orders model_relativeHlawka330Band0Box0380.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0380.orders model_relativeHlawka330Band0Box0380.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0380.caps j).Valid (53/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0380_0_valid
    · exact cap_relativeHlawka330Band0Box0380_1_valid
    · exact cap_relativeHlawka330Band0Box0380_2_valid
    · exact cap_relativeHlawka330Band0Box0380_3_valid
    · exact cap_relativeHlawka330Band0Box0380_4_valid
    · exact cap_relativeHlawka330Band0Box0380_5_valid
    · exact cap_relativeHlawka330Band0Box0380_6_valid
    · exact cap_relativeHlawka330Band0Box0380_7_valid
    · exact cap_relativeHlawka330Band0Box0380_8_valid
  have hExtra : model_relativeHlawka330Band0Box0380.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0380.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0380,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0380.signs i (model_relativeHlawka330Band0Box0380.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0380 p (53/16 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0380,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0380 valid_relativeHlawka330Band0Box0380
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (53/16 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (70169279/58300000 : ℝ) (258358449/116600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0380 p ha hb X h he ht

#print axioms solution
