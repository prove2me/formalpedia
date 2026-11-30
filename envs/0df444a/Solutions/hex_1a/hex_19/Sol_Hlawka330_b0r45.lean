-- Prove2me | solution 1 for Hlawka330.b0r45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:14:19.510176+00:00
-- url     : https://prove2.me/submissions/f7dc374b-fae2-4be8-849e-0303a17195ca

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (531/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (232269889797/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (50041997203/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1232269889797/1000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1232269889797/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(531/160:ℚ)) ⟨1232269889797, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6962021404233/5000000000000 : ℝ) ^ (531/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6962021404233/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(531/160:ℚ)) ⟨6962021404233, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (531/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(234770611/194700000:ℚ),(287042047/129800000:ℚ),(22401/31250:ℚ),(232269889797/1000000000000:ℚ),(50041997203/312500000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0450_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(30321/12500000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_0_valid : cap_relativeHlawka330Band0Box0450_0.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_0) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(30321/12500000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_1_valid : cap_relativeHlawka330Band0Box0450_1.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_1) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(86807/4000000:ℚ),(242397/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_2_valid : cap_relativeHlawka330Band0Box0450_2.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_2) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(30321/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_3_valid : cap_relativeHlawka330Band0Box0450_3.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_3) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2487961403007/2500000000000:ℚ),(1084329/50000000:ℚ),(1084329/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_4_valid : cap_relativeHlawka330Band0Box0450_4.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_4) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(150691/12500000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_5_valid : cap_relativeHlawka330Band0Box0450_5.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_5) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987952454101/5000000000000:ℚ),(86807/4000000:ℚ),(150691/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_6_valid : cap_relativeHlawka330Band0Box0450_6.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_6) (p:=(531/160:ℚ)) (caps:=![⟨(251657637/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0450_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000001037/2500000000000:ℚ),(1206371/100000000:ℚ),(1206371/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0450_7_valid : cap_relativeHlawka330Band0Box0450_7.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0450_7) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/312500000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0450 : ChartReplay 128 102 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 2348611212313730762979584567825180118969092333293062805262585659509157505154583996148403600023721328151223078192589727473515847158371862415252774769020420005012707024467665028541876790569667622121628538081659060062520145008589131927655356940555717974274863934522162687994183490332905413618671830331622562303353050822845391474299444678011551884778062828052367868501341188924231396160462439814101005661380765411141305260809436264181581534475320653410749018417691824599548895862794981681010545086802373356257221062168598316046428681399366058382353090140069535996612071626193000852596598749358428306509566068568407901340085320849981732694944894492017815285967871421634007354396026938387370225745331746224431295825330605483968152208856539762158055547921488545368632557889381458406681206373216931010488518629390506836650393308164142774891666232559214550487652790140525507590991362522018547886646593227159388161164893632058866087631701930715800761545937975694054353665098791990921217506496369384571654186505504767479088107796650348595441386755704679761602646941761742288194417563940690443757838922778190209428868180606397635637241975019788892820149240323453717308645231060929603374120305551008640147123083160785509569698039865090108437054950102930652762588241360510041267919642037032530694877806847239786173439235982021160624615210060671152958110989273217722456636048461272048882972758003039300129441892580021396861471853531095563075801950601571747161979788363904307046505801074421399398662944620245313332296870746635754887449199899802514219293041779453074125180966429418579318964398167083181359417699627456230952514276310431610510823244853625581648692103878660430976170356664043477457640318720564220843745281017785931447128858789642952076503348510217928310906902923382058043821037214379522284552055113194577125314263217036697578861454609623650265735495846273738846998910000081709201122845581821716768293816526577685590988337047900164261137029189666086169456961820913374144587016206138645781442342564274436968427409528062017346245053387206227252487653243552640994488074486920895269081279260122255542430926921132977071036110197973897079255182370881408897595974405641643732760772486931239744757508336828291933587814794963566288976608857863301639004660275891773322910939499404669505997969519274918668709018104881432976430213716418206040729735804794159864534349060769078500536034396929827302535892965164611558771576855003231603549125022054099072310800885243225537472664512303841736814324166188966747595042349555874650857989764961763579555860198002916893314029126053956252972311868708476451391119072499331415001661819703956230188621454706097392986544436 j.val
  caps := ![cap_relativeHlawka330Band0Box0450_0,cap_relativeHlawka330Band0Box0450_1,cap_relativeHlawka330Band0Box0450_2,cap_relativeHlawka330Band0Box0450_3,cap_relativeHlawka330Band0Box0450_4,cap_relativeHlawka330Band0Box0450_5,cap_relativeHlawka330Band0Box0450_6,cap_relativeHlawka330Band0Box0450_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0450_0 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676632199080859654818954836721329296450466729415901788436455555896199284714329281397582771248742954943659668224853070061695050103792527395524896095584062279554115352691097690126642753661997303025006580530648168501898679255449279809873425283244288 (-27482711689437881541/6490000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_1 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676532673756062802412263703210831674681249270488590321127891209760994126490948693776591957844448122312131689240762854834366448858449257457364250473308631210941689932473237764849240337252031660049611512009431018242308237199085365145425964513947777 (-687049198090338244455609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_2 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676764543539193268951195047232464903384769998769726492780994182742091237287504527231747305297552967602934286968614277389206818781947794197058693351987252051171121698444304475603234259786546044602644856463467423780942778361938772511666651898667264 (-68709252055850876947833/16225000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_3 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676620530055601973235929607925048303176049401413808928991471875001033671839135093919578877035748651528660679259188983583470017842675036863016096327160826410031184685857835514162398153190145162645624565122703372266565923835087092689155623458504833 (-343532804940197036643411/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_4 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676444583034140655194346059916302316672442101195007913095650737428321350145402515287274894364673297265572301458375702133012612244662433947349220391325657805727262231747224232287469474512389672671986070527749550615925257779727604589080580196405379 (-10734886284534149741643/2535156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_5 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676523479189285989983891596621163396414378854179382213138305222227819234556843713771264865289060597308748879738992971941237718128768117124270555988114336405105780241555206940252916814897600468505230194593708200826395180430619586538602539328442499 (-343523738096699826688977/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_6 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676814840163685055229796455103671581239965736881803269306890634757716508441672896724456624663230495507076395326223493602777816325249833427574763555408590037715035108845591833686044017955452209984495519100002820776411860756674797396083873262428420 (-171775482183956564491533/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_7 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3675064277999603778062361048840250028955692227611070557731135180081819951184117063420493496669803177914753829590104846314502490761546111923882640821405855767674753824734902430296160423008309428463929769337577177232598463408537858783528007453991172 (-686774798577631985130609/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_8 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3675223424750325886986842494807577295267782500109902886371297282233496502888556660693481207381953897251552128688867012130746396963948916416864559346118743492824903207255898477386724030298948073807054901429162476992865026240674432468281296362496260 (-343402263697579574938437/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_9 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676242979785271955553034226251794015998164337583608648735607546639982993002915287361565806422694230984261422055462202159941474491994558295803428655777932358708910141255577583094533921878629852156632616568792703098075121767812866283539319229128833 (-171748765374787676810283/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_10 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3676700676463453720392621496258041184141435834936101358757040099266667012602096084852447242151780391193564241818476189835637628273539035740717070623557950023238296297072022558739200780737012765057122975561987561917585741234582722583299430436659462 (-171770146878910628602509/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0450_11 : ReplayLeaf 102 8 := (decodeReplayLeaf 16 3671648795981811641102784276885594845489478993836437243801567421203465751507627718541685481237003961834273488919516364892312462035963857862283097007935094968511281721039621775764752875422401701833883181688895832594374549087391558161185485619552519 (-13722730379120229480423/3245000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0450 : ChartTree 102 8 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0450_0)
            (.leaf leaf_relativeHlawka330Band0Box0450_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0450_2)
            (.leaf leaf_relativeHlawka330Band0Box0450_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0450_4)
            (.leaf leaf_relativeHlawka330Band0Box0450_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0450_6)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0450_7)
              (.leaf leaf_relativeHlawka330Band0Box0450_8)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band0Box0450_9)
        (.leaf leaf_relativeHlawka330Band0Box0450_10)))
    (.leaf leaf_relativeHlawka330Band0Box0450_11)

private def supportIndex_relativeHlawka330Band0Box0450 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0450_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0450.support (supportIndex_relativeHlawka330Band0Box0450 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0450_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band0Box0450.support (supportIndex_relativeHlawka330Band0Box0450 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0450 : ∀ j, ((model_relativeHlawka330Band0Box0450.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0450 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0450_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0450 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0450_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0450_0_valid : leaf_relativeHlawka330Band0Box0450_0.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0450_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_1_valid : leaf_relativeHlawka330Band0Box0450_1.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0450_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_2_valid : leaf_relativeHlawka330Band0Box0450_2.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0450_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_3_valid : leaf_relativeHlawka330Band0Box0450_3.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0450_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_4_valid : leaf_relativeHlawka330Band0Box0450_4.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0450_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_5_valid : leaf_relativeHlawka330Band0Box0450_5.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0450_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_6_valid : leaf_relativeHlawka330Band0Box0450_6.Valid model_relativeHlawka330Band0Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0450_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_7_valid : leaf_relativeHlawka330Band0Box0450_7.Valid model_relativeHlawka330Band0Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0450_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_8_valid : leaf_relativeHlawka330Band0Box0450_8.Valid model_relativeHlawka330Band0Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0450_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_9_valid : leaf_relativeHlawka330Band0Box0450_9.Valid model_relativeHlawka330Band0Box0450 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band0Box0450_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_10_valid : leaf_relativeHlawka330Band0Box0450_10.Valid model_relativeHlawka330Band0Box0450 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band0Box0450_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0450_11_valid : leaf_relativeHlawka330Band0Box0450_11.Valid model_relativeHlawka330Band0Box0450 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0450) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band0Box0450_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0450 : tree_relativeHlawka330Band0Box0450.Valid model_relativeHlawka330Band0Box0450 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0450_0_valid,leaf_relativeHlawka330Band0Box0450_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0450_2_valid,leaf_relativeHlawka330Band0Box0450_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0450_4_valid,leaf_relativeHlawka330Band0Box0450_5_valid⟩,⟨leaf_relativeHlawka330Band0Box0450_6_valid,⟨leaf_relativeHlawka330Band0Box0450_7_valid,leaf_relativeHlawka330Band0Box0450_8_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0450_9_valid,leaf_relativeHlawka330Band0Box0450_10_valid⟩⟩,leaf_relativeHlawka330Band0Box0450_11_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0450 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0450.orders model_relativeHlawka330Band0Box0450.signs := by
    simpa only [model_relativeHlawka330Band0Box0450,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0450.orders model_relativeHlawka330Band0Box0450.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0450.orders model_relativeHlawka330Band0Box0450.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0450.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0450_0_valid
    · exact cap_relativeHlawka330Band0Box0450_1_valid
    · exact cap_relativeHlawka330Band0Box0450_2_valid
    · exact cap_relativeHlawka330Band0Box0450_3_valid
    · exact cap_relativeHlawka330Band0Box0450_4_valid
    · exact cap_relativeHlawka330Band0Box0450_5_valid
    · exact cap_relativeHlawka330Band0Box0450_6_valid
    · exact cap_relativeHlawka330Band0Box0450_7_valid
  have hExtra : model_relativeHlawka330Band0Box0450.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0450.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0450,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0450.signs i (model_relativeHlawka330Band0Box0450.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0450 p (531/160 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0450,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0450 valid_relativeHlawka330Band0Box0450
private def cap_relativeHlawka330Band0Box0451_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9975904911779/10000000000000:ℚ),(242397/100000000:ℚ),(86807/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0451_4_valid : cap_relativeHlawka330Band0Box0451_4.Valid (531/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0451_4) (p:=(531/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/312500000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(251657637/250000000000:ℚ)⟩,⟨(251657637/250000000000:ℚ),(3138798421/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0451 : ChartReplay 128 88 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative133d40n128 (by decide) (133/93:ℚ) 8729351777607081691758261074541462720729638933462537708059540848567299974263506457201058600252476801496000427752126305258117554270053602616838388176665431251857543722221858424244250015227455367406904653405869561910551120188808017440558447900194358317710810701276638506352510168761117376818612755419170180988793710496797071441499459321334306194290688162697094905545692930825004618184183402914478980028041305319265686126510458561358479712184392408273123953483831149752868338708625255675610296750392192310077446636832328581346513894719249259464572575268619514417259873679579575413623733116014848927568998111836302926012708623803508947434116161097035002252979390418805152843682614567887476505417671656163383908511533803847417908034420677629550415499731038163993935648693749454372729625567504116589775509937737488822067576535096718949635619826881166741359842979820529045910662697096604490554111089649357359478777552644446790502151565497168276511048144833341163740724930951388501498675417582599098196118885368640017356350159840974181832065232620494711446681808666303479026724185642117874880273405959955355534033143778852677869252638915937169510704043004733873475742184538815781471154988164852197758084337839616007186753418920512298624324753826594193837146357077471977791081126150903000299251406529897429492213468271230123929167663402323972155903655395649701911136114002802545301323682227429831121912839663859750957532948277502207971578218151964431449781448676916283270636765606610282396397432243351224630228473975360192731755360867838328533953348336061218088572617962894279421556745098006158851022557554812202119079879952253722042227673989391058366639776782355525371898682877178734708832414250457170490163006227816991057108789616636236468289915590886931592108814796938772616412318617855744484301896822425603121406598758614169930805124442636862197622392824215067648981489933609989044238685799572375382054185312192143725608298989379371204212945775234933749301808949427226254440391944313697230329306882888872228304911102190298192828102716343072306072645648207441886738348302407723058436331860827231949658061736284400511631953646463011207535900135431077852337377560969460760188491350636984266784341232200169680790152022090545554131501731300922645496774946441117597540576672424780060892080 j.val
  caps := ![cap_relativeHlawka330Band0Box0450_3,cap_relativeHlawka330Band0Box0450_0,cap_relativeHlawka330Band0Box0450_1,cap_relativeHlawka330Band0Box0450_2,cap_relativeHlawka330Band0Box0451_4,cap_relativeHlawka330Band0Box0450_5,cap_relativeHlawka330Band0Box0450_6,cap_relativeHlawka330Band0Box0450_4,cap_relativeHlawka330Band0Box0450_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0451_0 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3676809292167301782747371811498143410836912192223241973439543524355148422859325716629562151211568323399473020117505809027229048541832561256666611108391422577328250997441336736357013783321398356524182233905770351915318642547200462828441873586413824 (-171775222656125405054033/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_1 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3676817184387509689908065383282808130780659608893492390225780038758054769865796789730446584317062817944189756238160808646129097540814847153037878044283059778277492182235068447316013103535364651179589863014049298193733399962918894715641591027294464 (-687102358937522063918411/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_2 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3675453054497358002531472791722769888299803936258435436398962187108424405535644526215837750493166912606719685871971383709535850952960482311709320207947409350888748931553895598074371896396325380592456664227580469093186308230155950078222606212096256 (-686847430357965357590457/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_3 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3674354551213403841140097289300392129901351522972893175446279278749492891224942550872553346470244562375015306064292695281416630645339411705609817443978052862241717036237902736358283029691043109267201385782521071954832129912246811874488886088016002 (-171660539371738919060283/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_4 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3674539823036298998214812931101790019647025460395667138322977429521157099060860855217067872091652267410287011916225630313056047732336464716013880427074182189047772750133712431608832034542063580912033661340435057713414931814966980782009215518859520 (-13733535566461555253423/3245000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_5 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3676184608612052999353752119329081819255494565950779381470878844173759896334039105194513247272674666668228632315723638857306514291949284688239188052793109306188501602003537599793472439943930581302775047352631658069846874042124204315282845259358466 (-686984152525581411150591/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_6 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3674614629823217849551632572336818151184810548144467951236620201450546545902868407305587181888372834024313380793244233493478277142142286338322891172573598446812141333990567708286085341288592039522365498026041320260538286907479054141427956989001856 (-343345381705794773415009/81125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_7 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3674617755454982816326560183598643511100234037902657738237047216671824291206775062436980398341273596577270937993487850518822946506590736099132098894509497397452836213507999717861887833478386764598438301510993118000833212283152521620347435058811010 (-171672835750761024758759/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_8 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3676269078810512671303174822218458824966206609801020189733676603207028182128212037346073194262098448737362790658918042269776312382423191025732364236365008876026418442181508032416512675301436615762517398409544613032359413454986422406870378255573248 (-274799980965001629/64900000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_9 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3675923279749532969055121827551864031405805638333168621259179310112345529952656783904926812218367399696610883143189590560238564140253928556567310668265945152922861386206668399228495957904242586216604873209349862754946039400950465555336730434167040 (-686935313939916718495661/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_10 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3674601997061498873934555735673841367538377097896769694467357196081807042834580339646374063822419836109526986121765349729179277277371880241071356714547269033332802617557920818443481003959438305272286201604660335574836250314072678072023200020390144 (-686688417163156609558463/162250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_11 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3673938112874525522981182289692959021335058200969222955683266542584061893135569364000453122271896977471610411752902128760426142626915262216673205074265204647815234317527364731451206565072718729400515994686158188657314025109582186828814298305093888 (-171641086142144172104033/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_12 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3676575937709082407625373755001994769535085326246989863095342807150209798471265773220076706647233260807288750670079346279334688754785644177236193446095639141074296373822252249070187673856365653978656926980091341266834469588718413506198575820136704 (-171764318749580782153763/40562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0451_13 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3676139104622934389736486463772535104152705874680033526853591795750711985009606728435775176568364860445037712288872384627163302358674733067384451257246672152762044613892492850420395611369617251242924389408833959064439163636030617225166868060717186 (-343487826040886601243057/81125000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0451 : ChartTree 88 9 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0451_0)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0451_1)
            (.leaf leaf_relativeHlawka330Band0Box0451_2)))
        (.leaf leaf_relativeHlawka330Band0Box0451_3))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0451_4)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0451_5)
            (.leaf leaf_relativeHlawka330Band0Box0451_6)))
        (.leaf leaf_relativeHlawka330Band0Box0451_7)))
    (.split 0 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0451_8)
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0451_9)
            (.leaf leaf_relativeHlawka330Band0Box0451_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band0Box0451_11)
          (.leaf leaf_relativeHlawka330Band0Box0451_12)))
      (.leaf leaf_relativeHlawka330Band0Box0451_13))

private def supportIndex_relativeHlawka330Band0Box0451 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0451_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0451.support (supportIndex_relativeHlawka330Band0Box0451 0 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0451_through88 : ∀ j : Fin 24, ((model_relativeHlawka330Band0Box0451.support (supportIndex_relativeHlawka330Band0Box0451 64 (by decide) j)).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0451 : ∀ j, ((model_relativeHlawka330Band0Box0451.support j).witness).Valid supportGridRelative133d40n128 (133/93:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0451 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0451_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0451 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0451_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0451_0_valid : leaf_relativeHlawka330Band0Box0451_0.Valid model_relativeHlawka330Band0Box0451 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0451_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_1_valid : leaf_relativeHlawka330Band0Box0451_1.Valid model_relativeHlawka330Band0Box0451 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0451_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_2_valid : leaf_relativeHlawka330Band0Box0451_2.Valid model_relativeHlawka330Band0Box0451 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0451_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_3_valid : leaf_relativeHlawka330Band0Box0451_3.Valid model_relativeHlawka330Band0Box0451 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0451_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_4_valid : leaf_relativeHlawka330Band0Box0451_4.Valid model_relativeHlawka330Band0Box0451 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0451_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_5_valid : leaf_relativeHlawka330Band0Box0451_5.Valid model_relativeHlawka330Band0Box0451 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0451_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_6_valid : leaf_relativeHlawka330Band0Box0451_6.Valid model_relativeHlawka330Band0Box0451 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0451_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_7_valid : leaf_relativeHlawka330Band0Box0451_7.Valid model_relativeHlawka330Band0Box0451 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0451_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_8_valid : leaf_relativeHlawka330Band0Box0451_8.Valid model_relativeHlawka330Band0Box0451 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0451_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_9_valid : leaf_relativeHlawka330Band0Box0451_9.Valid model_relativeHlawka330Band0Box0451 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band0Box0451_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_10_valid : leaf_relativeHlawka330Band0Box0451_10.Valid model_relativeHlawka330Band0Box0451 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0451_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_11_valid : leaf_relativeHlawka330Band0Box0451_11.Valid model_relativeHlawka330Band0Box0451 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0451_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_12_valid : leaf_relativeHlawka330Band0Box0451_12.Valid model_relativeHlawka330Band0Box0451 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0451_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0451_13_valid : leaf_relativeHlawka330Band0Box0451_13.Valid model_relativeHlawka330Band0Box0451 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0451) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0451_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0451 : tree_relativeHlawka330Band0Box0451.Valid model_relativeHlawka330Band0Box0451 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0451_0_valid,⟨leaf_relativeHlawka330Band0Box0451_1_valid,leaf_relativeHlawka330Band0Box0451_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0451_3_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0451_4_valid,⟨leaf_relativeHlawka330Band0Box0451_5_valid,leaf_relativeHlawka330Band0Box0451_6_valid⟩⟩,leaf_relativeHlawka330Band0Box0451_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0451_8_valid,⟨leaf_relativeHlawka330Band0Box0451_9_valid,leaf_relativeHlawka330Band0Box0451_10_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0451_11_valid,leaf_relativeHlawka330Band0Box0451_12_valid⟩⟩,leaf_relativeHlawka330Band0Box0451_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0451 (p : ℝ) (hpa : (531/160 : ℝ)≤p) (hpb : p≤(133/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0451.orders model_relativeHlawka330Band0Box0451.signs := by
    simpa only [model_relativeHlawka330Band0Box0451,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0451.orders model_relativeHlawka330Band0Box0451.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0451.orders model_relativeHlawka330Band0Box0451.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0451.caps j).Valid (531/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0450_3_valid
    · exact cap_relativeHlawka330Band0Box0450_0_valid
    · exact cap_relativeHlawka330Band0Box0450_1_valid
    · exact cap_relativeHlawka330Band0Box0450_2_valid
    · exact cap_relativeHlawka330Band0Box0451_4_valid
    · exact cap_relativeHlawka330Band0Box0450_5_valid
    · exact cap_relativeHlawka330Band0Box0450_6_valid
    · exact cap_relativeHlawka330Band0Box0450_4_valid
    · exact cap_relativeHlawka330Band0Box0450_7_valid
  have hExtra : model_relativeHlawka330Band0Box0451.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0451.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0451,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0451.signs i (model_relativeHlawka330Band0Box0451.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0451 p (531/160 : ℝ) (133/40:ℚ) (133/93:ℚ) supportGridRelative133d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative133d40n128,support_relativeHlawka330Band0Box0451,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0451 valid_relativeHlawka330Band0Box0451
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (531/160 : ℝ)≤p) (hb : p≤(133/40 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (234770611/194700000 : ℝ) (287042047/129800000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0450 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0451 p ha hb X h he ht

#print axioms solution
