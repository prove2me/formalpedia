-- Prove2me | solution 1 for Hlawka330.b0r49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:13:13.939026+00:00
-- url     : https://prove2.me/submissions/b0387935-1d02-466c-b21e-80522f551c0b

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1063/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2320277975783/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1599429380719/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12320277975783/10000000000000 : ℝ) ^ (1063/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12320277975783/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1063/320:ℚ)) ⟨12320277975783, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6959853678251/5000000000000 : ℝ) ^ (1063/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6959853678251/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1063/320:ℚ)) ⟨6959853678251, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1063/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(1411242709/1169300000:ℚ),(5166550779/2338600000:ℚ),(22401/31250:ℚ),(2320277975783/10000000000000:ℚ),(1599429380719/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0490_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000939/2500000000000:ℚ),(48171/100000000:ℚ),(24077/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_0_valid : cap_relativeHlawka330Band0Box0490_0.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_0) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(500073611/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(500073611/5000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000939/2500000000000:ℚ),(24077/10000000:ℚ),(24077/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_1_valid : cap_relativeHlawka330Band0Box0490_1.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_1) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1249699064011/1250000000000:ℚ),(43337/10000000:ℚ),(240753/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_2_valid : cap_relativeHlawka330Band0Box0490_2.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_2) (p:=(1063/320:ℚ)) (caps:=![⟨(500073611/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(500073611/5000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494004548497/2500000000000:ℚ),(120301/50000000:ℚ),(431863/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_3_valid : cap_relativeHlawka330Band0Box0490_3.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_3) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494004548497/2500000000000:ℚ),(431863/20000000:ℚ),(120301/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_4_valid : cap_relativeHlawka330Band0Box0490_4.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_4) (p:=(1063/320:ℚ)) (caps:=![⟨(10001104139/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000939/2500000000000:ℚ),(24077/10000000:ℚ),(1200043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_5_valid : cap_relativeHlawka330Band0Box0490_5.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_5) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000939/2500000000000:ℚ),(1200043/100000000:ℚ),(24077/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_6_valid : cap_relativeHlawka330Band0Box0490_6.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_6) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976018191601/10000000000000:ℚ),(431863/20000000:ℚ),(1199209/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_7_valid : cap_relativeHlawka330Band0Box0490_7.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_7) (p:=(1063/320:ℚ)) (caps:=![⟨(10001104139/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10001104139/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976018191601/10000000000000:ℚ),(1199209/100000000:ℚ),(431863/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_8_valid : cap_relativeHlawka330Band0Box0490_8.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_8) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(10001104139/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0490_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1200043/100000000:ℚ),(1200043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0490_9_valid : cap_relativeHlawka330Band0Box0490_9.Valid (1063/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0490_9) (p:=(1063/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(50003680393/5000000000000:ℚ),(50003680393/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0490 : ChartReplay 128 73 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 415030383173684977730033267378890731460664459717489565515424512346949058217683504114915882039762709104465111080498994842791963962462026761530757085287170102006735306099933279879314022030843981910687040076991050128857958443181286252334288087957804228243185994659950544078678065727366550341556190726455097339556789273086421479446811100446595576513690065324374175573595360818161147577166017887556579083754238308982982496830302373517453113992109795923207037037882407484616108816034272937958628143733678039281309848982627950906933358386829620836056430206200921857878197560540429544547604799868572319154872578115928078031007539323037336976880406950253921448212076893952917178072139897335812290298808440978849324627929516315988178882611192375239431236391243093813365502800725854005686161336541025259043230688208500455058862583077250817427935844651961293561561410324561828331603932037738940448388597479048135279027509065212371967329509107211223194760597010608922748146505343475851930238279307258224603272541483660222729843396710668539790763838164583556079115791795078902769084597826863587037026245431789327965362694368163222433093878395136974701138250595085821982347549882970990109273639596480269937032552348529621325806918363040757375741095270495456675362619688822187045168974659878321363252374555067023288197870720783069198082362180382811736308164729045817443736280683982299880878698499092684882479940683422707920893647940515759410818864672934121329952137485267525454219203252312361430150398155400950095157269948232767383866195983247709227469666452917717232212845053621482826965221173183925221714415039881416403623700894604161373633255135015186977582942835327104256939776934698420192838328992913902508648311334609613329989528282499602521389416222753843042660840765640671253499931165244059762177151938736997140751097396872900901538552681357644017709258596429457309139825510324766821451383222126500 j.val
  caps := ![cap_relativeHlawka330Band0Box0490_0,cap_relativeHlawka330Band0Box0490_1,cap_relativeHlawka330Band0Box0490_2,cap_relativeHlawka330Band0Box0490_3,cap_relativeHlawka330Band0Box0490_4,cap_relativeHlawka330Band0Box0490_5,cap_relativeHlawka330Band0Box0490_6,cap_relativeHlawka330Band0Box0490_7,cap_relativeHlawka330Band0Box0490_8,cap_relativeHlawka330Band0Box0490_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0490_0 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3682088510266015185230900957545616359534863737622712326689676079742944427617941769886568435287181696426951950860628271588686869474354326897862777887826594509082201669707210286381622484832510210046819627540345443604262742863372770483998412630306945 (-6198618203797606827249051/1461625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_1 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3682219109579946668030721074930393788575075655392278752387469639594636966628247660274942334566919359948332368119438519609329173053851636149211243848475497628034782149147355839666773237327395200824489506833850089238535704057256246291295965003559170 (-15497095329984146927493/3654062500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_2 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3682493592142812095184072672790056468079558448332261723611589029165502133929171706687305691964847057613456857714707343792202821474115931707611428627182873967903129172690700399022424100463035911905377770249443344788229912513573585328354342497071362 (-6199300128169890243545349/1461625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_3 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3676609590344423443203002089488227544072028801942873321063622755106047639832915434892383435072619296400165787771729023539128317178380135683139014569483648448479963179696179561297017751115990697414032089520993209730137978262277145607082452067725569 (-495151580618939555283/116930000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_4 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3682356246673653544682828967401692901702679080606548675388518690004400811428681764958321181608348444233046816657865670137832627636680673807460201860488349245144220999744239066922325067260545095958796097877216326002583058189566533242150690807263489 (-247962758948037548709/58465000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_5 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3681405820194585865762934232655846298800038593421619375239221776842990712000571039600248451607387645478675998914560234734447511798773668970931059966784273110289812406967231418991461062149080922178295769341502773625216275987314368847556458715738242 (-49579751789024184250209/11693000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_6 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3681685355862138960540537722040272456022019534899641074533892953279346616247285046255269881349226590605293594375696588617673377013171994615023876470382257039184335665692711326703145815709260863586266034604057263012211253609049869593093907543142661 (-6197939605201472648308017/1461625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_7 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3682352574056329185259897464090119143445835739766687785606679549628586313960757736962029847019692972229508102068611539079306333817651567046355422050393276684010810429398945699701011465862894592926682407047355227824622740963192404822598031773970693 (-12398125637059374594480237/2923250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_8 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3681550667179981303572187380760080349054614543171148031459993501295705973519071478635408677947813458316153900378239035870513760388384364088309988237654533951350796469758744821223961838904611985484361490403399278796796420376039976613062028197593216 (-3098856383764904616883017/730812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_9 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3678766849295048378313237923679643092077993569100085156750128542805436384881679273608346384294915869667944989385303810401622466991786193903540656313247559151142907894080324225103954544007928125044905961525635248865471972038601859560268644919894144 (-4954421221223262944022807/1169300000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_10 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3681212057072061395174655019891238729463727022337080157237084585450437392797323498270951748866595501117111172586749359964910168737635267599640332582996216973669136191188227833707871445779234518120572687629033951279396744179659529000925870395166848 (-6197142825619700436879483/1461625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_11 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3682333143045520719815633419263591804799896547926323278763298113497096446242037733191987912954533758477660917152626781040639442861193576771244925125880406103225411446390285247048907628461307584505909115597661998815239482925033417668254770755690624 (-12398060206397850236057637/2923250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0490_12 : ReplayLeaf 73 10 := (decodeReplayLeaf 16 3679323993157232931608548254348945555851374554201663553917746490501146250773060334543718991649026720387045167750513012906124513559808336020589030740143136896712552647367253839433363285180198588900110981046157240248859076676522254804288917975466112 (-24775857419629665952620009/5846500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0490 : ChartTree 73 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band0Box0490_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0490_1)
                  (.leaf leaf_relativeHlawka330Band0Box0490_2)))
              (.leaf leaf_relativeHlawka330Band0Box0490_3))
            (.leaf leaf_relativeHlawka330Band0Box0490_4))
          (.leaf leaf_relativeHlawka330Band0Box0490_5))
        (.leaf leaf_relativeHlawka330Band0Box0490_6))
      (.leaf leaf_relativeHlawka330Band0Box0490_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0490_8)
            (.leaf leaf_relativeHlawka330Band0Box0490_9))
          (.leaf leaf_relativeHlawka330Band0Box0490_10))
        (.leaf leaf_relativeHlawka330Band0Box0490_11))
      (.leaf leaf_relativeHlawka330Band0Box0490_12))

private def supportIndex_relativeHlawka330Band0Box0490 {n : ℕ} (start : ℕ) (h : start+n≤73)
    (j : Fin n) : Fin 73 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0490_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0490.support (supportIndex_relativeHlawka330Band0Box0490 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0490_through73 : ∀ j : Fin 9, ((model_relativeHlawka330Band0Box0490.support (supportIndex_relativeHlawka330Band0Box0490 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0490 : ∀ j, ((model_relativeHlawka330Band0Box0490.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0490 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0490_through64 a
    rwa [hEq] at hValid
  by_cases ht73 : j.val<73
  · let a : Fin 9 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0490 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0490_through73 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0490_0_valid : leaf_relativeHlawka330Band0Box0490_0.Valid model_relativeHlawka330Band0Box0490 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0490_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_1_valid : leaf_relativeHlawka330Band0Box0490_1.Valid model_relativeHlawka330Band0Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_relativeHlawka330Band0Box0490_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_2_valid : leaf_relativeHlawka330Band0Box0490_2.Valid model_relativeHlawka330Band0Box0490 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band0Box0490_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_3_valid : leaf_relativeHlawka330Band0Box0490_3.Valid model_relativeHlawka330Band0Box0490 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0490_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_4_valid : leaf_relativeHlawka330Band0Box0490_4.Valid model_relativeHlawka330Band0Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0490_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_5_valid : leaf_relativeHlawka330Band0Box0490_5.Valid model_relativeHlawka330Band0Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0490_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_6_valid : leaf_relativeHlawka330Band0Box0490_6.Valid model_relativeHlawka330Band0Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0490_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_7_valid : leaf_relativeHlawka330Band0Box0490_7.Valid model_relativeHlawka330Band0Box0490 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0490_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_8_valid : leaf_relativeHlawka330Band0Box0490_8.Valid model_relativeHlawka330Band0Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0490_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_9_valid : leaf_relativeHlawka330Band0Box0490_9.Valid model_relativeHlawka330Band0Box0490 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0490_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_10_valid : leaf_relativeHlawka330Band0Box0490_10.Valid model_relativeHlawka330Band0Box0490 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0490_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_11_valid : leaf_relativeHlawka330Band0Box0490_11.Valid model_relativeHlawka330Band0Box0490 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0490_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0490_12_valid : leaf_relativeHlawka330Band0Box0490_12.Valid model_relativeHlawka330Band0Box0490 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0490) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0490_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0490 : tree_relativeHlawka330Band0Box0490.Valid model_relativeHlawka330Band0Box0490 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0490_0_valid,⟨leaf_relativeHlawka330Band0Box0490_1_valid,leaf_relativeHlawka330Band0Box0490_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0490_3_valid⟩,leaf_relativeHlawka330Band0Box0490_4_valid⟩,leaf_relativeHlawka330Band0Box0490_5_valid⟩,leaf_relativeHlawka330Band0Box0490_6_valid⟩,leaf_relativeHlawka330Band0Box0490_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0490_8_valid,leaf_relativeHlawka330Band0Box0490_9_valid⟩,leaf_relativeHlawka330Band0Box0490_10_valid⟩,leaf_relativeHlawka330Band0Box0490_11_valid⟩,leaf_relativeHlawka330Band0Box0490_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0490 (p : ℝ) (hpa : (1063/320 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (1411242709/1169300000 : ℝ) (5166550779/2338600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0490.orders model_relativeHlawka330Band0Box0490.signs := by
    simpa only [model_relativeHlawka330Band0Box0490,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0490.orders model_relativeHlawka330Band0Box0490.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0490.orders model_relativeHlawka330Band0Box0490.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0490.caps j).Valid (1063/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0490_0_valid
    · exact cap_relativeHlawka330Band0Box0490_1_valid
    · exact cap_relativeHlawka330Band0Box0490_2_valid
    · exact cap_relativeHlawka330Band0Box0490_3_valid
    · exact cap_relativeHlawka330Band0Box0490_4_valid
    · exact cap_relativeHlawka330Band0Box0490_5_valid
    · exact cap_relativeHlawka330Band0Box0490_6_valid
    · exact cap_relativeHlawka330Band0Box0490_7_valid
    · exact cap_relativeHlawka330Band0Box0490_8_valid
    · exact cap_relativeHlawka330Band0Box0490_9_valid
  have hExtra : model_relativeHlawka330Band0Box0490.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0490.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0490,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0490.signs i (model_relativeHlawka330Band0Box0490.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0490 p (1063/320 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0490,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0490 valid_relativeHlawka330Band0Box0490
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1063/320 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (1411242709/1169300000 : ℝ) (5166550779/2338600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0490 p ha hb X h he ht

#print axioms solution
