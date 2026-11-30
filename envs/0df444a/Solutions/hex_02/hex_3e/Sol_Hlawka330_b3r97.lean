-- Prove2me | solution 1 for Hlawka330.b3r97
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:23:11.069134+00:00
-- url     : https://prove2.me/submissions/117d0b0f-a7a8-4b25-a59e-85655c5e77c8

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

def gridExponentsRelative7d2n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109545632238, 10109545632241), (10219431470762, 10219431470765), (10329655942937, 10329655942940),
  (10440217495370, 10440217495373), (10551114593524, 10551114593527), (10662345721351, 10662345721354), (10773909380934, 10773909380937),
  (10885804092135, 10885804092138), (10998028392256, 10998028392259), (11110580835706, 11110580835709), (11223459993681, 11223459993684),
  (11336664453846, 11336664453849), (11450192820032, 11450192820035), (11564043711935, 11564043711938), (11678215764826, 11678215764829),
  (11792707629269, 11792707629272), (11907517970841, 11907517970844), (12022645469865, 12022645469868), (12138088821148, 12138088821151),
  (12253846733720, 12253846733723), (12369917930588, 12369917930591), (12486301148492, 12486301148495), (12602995137663, 12602995137666),
  (12719998661592, 12719998661595), (12837310496807, 12837310496810), (12954929432642, 12954929432645), (13072854271031, 13072854271034),
  (13191083826289, 13191083826292), (13309616924907, 13309616924910), (13428452405353, 13428452405356), (13547589117871, 13547589117874),
  (13667025924289, 13667025924292), (13786761697835, 13786761697838), (13906795322944, 13906795322947), (14027125695085, 14027125695088),
  (14147751720584, 14147751720587), (14268672316447, 14268672316450), (14389886410197, 14389886410200), (14511392939706, 14511392939709),
  (14633190853036, 14633190853039), (14755279108277, 14755279108280), (14877656673397, 14877656673400), (15000322526087, 15000322526090),
  (15123275653618, 15123275653621), (15246515052690, 15246515052693), (15370039729293, 15370039729296), (15493848698570, 15493848698573),
  (15617940984678, 15617940984681), (15742315620655, 15742315620658), (15866971648290, 15866971648293), (15991908117995, 15991908117998),
  (16117124088681, 16117124088684), (16242618627631, 16242618627634), (16368390810385, 16368390810388), (16494439720617, 16494439720620),
  (16620764450022, 16620764450025), (16747364098204, 16747364098207), (16874237772560, 16874237772563), (17001384588176, 17001384588179),
  (17128803667715, 17128803667718), (17256494141317, 17256494141320), (17384455146494, 17384455146497), (17512685828026, 17512685828029),
  (17641185337869, 17641185337872), (17769952835049, 17769952835052), (17898987485575, 17898987485578), (18028288462339, 18028288462342),
  (18157854945027, 18157854945030), (18287686120030, 18287686120033), (18417781180351, 18417781180354), (18548139325524, 18548139325527),
  (18678759761523, 18678759761526), (18809641700681, 18809641700684), (18940784361609, 18940784361612), (19072186969112, 19072186969115),
  (19203848754111, 19203848754114), (19335768953565, 19335768953568), (19467946810396, 19467946810399), (19600381573409, 19600381573412),
  (19733072497223, 19733072497226), (19866018842196, 19866018842199), (19999219874355, 19999219874358), (20132674865321, 20132674865324),
  (20266383092248, 20266383092251), (20400343837748, 20400343837751), (20534556389827, 20534556389830), (20669020041820, 20669020041823),
  (20803734092326, 20803734092329), (20938697845144, 20938697845147), (21073910609211, 21073910609214), (21209371698541, 21209371698544),
  (21345080432165, 21345080432168), (21481036134070, 21481036134073), (21617238133141, 21617238133144), (21753685763108, 21753685763111),
  (21890378362481, 21890378362484), (22027315274502, 22027315274505), (22164495847087, 22164495847090), (22301919432772, 22301919432775),
  (22439585388662, 22439585388665), (22577493076377, 22577493076380), (22715641861999, 22715641862002), (22854031116028, 22854031116031),
  (22992660213324, 22992660213327), (23131528533066, 23131528533069), (23270635458695, 23270635458698), (23409980377875, 23409980377878),
  (23549562682443, 23549562682446), (23689381768360, 23689381768363), (23829437035671, 23829437035674), (23969727888456, 23969727888459),
  (24110253734788, 24110253734791), (24251013986690, 24251013986693), (24392008060092, 24392008060095), (24533235374789, 24533235374792),
  (24674695354398, 24674695354401), (24816387426320, 24816387426323), (24958311021700, 24958311021703), (25100465575381, 25100465575384),
  (25242850525876, 25242850525879), (25385465315319, 25385465315322), (25528309389434, 25528309389437), (25671382197493, 25671382197496),
  (25814683192285, 25814683192288), (25958211830072, 25958211830075), (26101967570560, 26101967570563), (26245949876860, 26245949876863),
  (26390158215456, 26390158215459)
]

def supportGridRelative7d2n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative7d2n128[i.val]!⟩

theorem supportGridValidRelative7d2n128 : supportGridRelative7d2n128.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (1119/320 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (219229415893/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1498926875387/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1219229415893/1000000000000 : ℝ) ^ (1119/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1219229415893/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(1119/320:ℚ)) ⟨1219229415893, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13691221034317/10000000000000 : ℝ) ^ (1119/320 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13691221034317/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(1119/320:ℚ)) ⟨13691221034317, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (1119/320 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(3271732387/2573700000:ℚ),(4495495803/2144750000:ℚ),(727283/1000000:ℚ),(219229415893/1000000000000:ℚ),(1498926875387/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0970_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(19871/12500000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_0_valid : cap_relativeHlawka330Band3Box0970_0.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_0) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996319679787/2000000000000:ℚ),(158889/100000000:ℚ),(203887/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_1_valid : cap_relativeHlawka330Band3Box0970_1.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_1) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(19871/12500000:ℚ),(111879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_2_valid : cap_relativeHlawka330Band3Box0970_2.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_2) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996319679787/2000000000000:ℚ),(203887/12500000:ℚ),(158889/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_3_valid : cap_relativeHlawka330Band3Box0970_3.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_3) (p:=(1119/320:ℚ)) (caps:=![⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111879/12500000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_4_valid : cap_relativeHlawka330Band3Box0970_4.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_4) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981598398329/10000000000000:ℚ),(203887/12500000:ℚ),(89459/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_5_valid : cap_relativeHlawka330Band3Box0970_5.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_5) (p:=(1119/320:ℚ)) (caps:=![⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(111879/12500000:ℚ),(111879/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_6_valid : cap_relativeHlawka330Band3Box0970_6.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_6) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0970_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981598398329/10000000000000:ℚ),(89459/10000000:ℚ),(203887/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0970_7_valid : cap_relativeHlawka330Band3Box0970_7.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0970_7) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(15692836989/2000000000000:ℚ),(15692836989/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0970 : ChartReplay 128 50 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 14946741838876465445833590894487200222220071736323875142177529488565116798833915234843400151057115237756683847839534604262321795276652041823590388205277797334659131987710898259518475782971878766771605135581383164523093679550262679024107550427583531901516458457248126548311511364314779394670148227407039226373128200680752790055557740687734271144874654121062031104146509307680926256925628016052898190147762469755169883121940911791323143240677724671021790482016809430666309984109802938119105817689876012167614930697333840817492603919298897700809767373706244526657265140028304147438360122822011848620864434911795446929556744263602233539546456589205316980339732468780553847444242133579435220132758361994858664663455486287768636051433765932617191423628469151570992178410737149892611823089881359200536795454356873918237490032176892138104406058985930733883812776023968418581342133024154823025326982546393847015688977685891203006734613652646892224829455665058277655878624479403339070214942365115845745510644212277016167720541139371246528466132266095361345591544915850854525833591004617142725175028201000720774699780810213547352929117351286318997733174222333366326367462007593758541178681674240682526422715509408955819903814486558723002775717992543467616136793481910755071315671511169430102365261460910216 j.val
  caps := ![cap_relativeHlawka330Band3Box0970_0,cap_relativeHlawka330Band3Box0970_1,cap_relativeHlawka330Band3Box0970_2,cap_relativeHlawka330Band3Box0970_3,cap_relativeHlawka330Band3Box0970_4,cap_relativeHlawka330Band3Box0970_5,cap_relativeHlawka330Band3Box0970_6,cap_relativeHlawka330Band3Box0970_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0970_0 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4017511619849954852009437878051049149075441017292187510090739907700594895210159172779432689757040345039015635910724349173179027785046177030857265470199835787437383193905490918151797252795975202574349453263505272063974409207058107858805324558704896 (-4962134469611374057861599/1072375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_1 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4012466511570471250058469494358523349804190797319670443921682040182349636612246527726291059814228880831755505619345604766770442617729428552200626637202524998710514821637027101230373653455815359863384634914018887895168950920094069499534820735525120 (-9911806142323675777720263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_2 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4015431876567111883029675629889985636969920254882634789707474903635804192124325252361426536194860440361725141932308070251115830375249485440961536866575976429891915891160354577487773219796681979977220625065598593788221619822217626981843091758326016 (-9919131714584656948755999/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_3 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4017205907016366093114702962078115541289936440853772575849376499161819714282628943189911677620787766233031355550230887978673635465709650797784854347133387425288053329681656300637603894636867773533258353874385141436693416179105252101438119846002818 (-1240439222316679363894833/268093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_4 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4017317960915156137251774805198417790466957129784189323567615392766824362366275640157576200008932944966395774555032388871606968562286994627955107899980236718164801601727383837464186361045221246690942506881867787005413719140537059159793921997824130 (-79390324493645120223/17158000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_5 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4017208954507337589346691013638608153201114955478709871248443229880424618526364310829210587619646179256857816786583643916850066787138558868125402237776050094014004300850483019686158370420258797783249757725016718861258330784375969588473762504057090 (-4961760584927446861636599/1072375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_6 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4017372164579354354293303741731585800241141202636021440172102706351118499848693672454211466661710297390682127265681482567243173969062635728299796081451954231839318743266265739837965864041589490119592488162743445386706524954002670580989275891933312 (-9923924380172051536161599/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_7 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4011499805759291888462721322312185384795816170951799699007170920201792917110077459750438247237675334097345085205411203030360574768697617682927075879250826953791075849058896300183873753452264088580922111715957975684968793830729948331784514276196480 (-198188362275230290239/42895000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_8 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4013227160107516238773824160135019186921044860200032315973478214955362664363863668332891039133481574497278841221326426595679906216292142069503182935430764774141938519236466062455019047620676164722811346197973112080759741400651058853833882542264448 (-991368510951152312520467/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_9 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4013986350016402804136018089006358870532051226093190930139504735665669134794935119125699317391601400418032452212553681244494745295033016247328316178384259836762012777656991295521791342672045454730786758335310667273941129996941931942940865439457408 (-9915560494664499813897741/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0970_10 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 4016302104544465485302499730642413388499127511063341221236489454088697634538448693965839143344115728129363335297618886895687544907414299038219491682957291895393508113111224839345047025350592080967618956483851037573999639675003872811717575570112640 (-9921281130462362379897741/2144750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0970 : ChartTree 50 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0970_0)
              (.leaf leaf_relativeHlawka330Band3Box0970_1))
            (.leaf leaf_relativeHlawka330Band3Box0970_2))
          (.leaf leaf_relativeHlawka330Band3Box0970_3))
        (.leaf leaf_relativeHlawka330Band3Box0970_4))
      (.leaf leaf_relativeHlawka330Band3Box0970_5))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0970_6)
            (.leaf leaf_relativeHlawka330Band3Box0970_7))
          (.leaf leaf_relativeHlawka330Band3Box0970_8))
        (.leaf leaf_relativeHlawka330Band3Box0970_9))
      (.leaf leaf_relativeHlawka330Band3Box0970_10))

private theorem support_relativeHlawka330Band3Box0970 : ∀ j, ((model_relativeHlawka330Band3Box0970.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0970_0_valid : leaf_relativeHlawka330Band3Box0970_0.Valid model_relativeHlawka330Band3Box0970 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0970_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_1_valid : leaf_relativeHlawka330Band3Box0970_1.Valid model_relativeHlawka330Band3Box0970 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0970_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_2_valid : leaf_relativeHlawka330Band3Box0970_2.Valid model_relativeHlawka330Band3Box0970 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0970_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_3_valid : leaf_relativeHlawka330Band3Box0970_3.Valid model_relativeHlawka330Band3Box0970 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0970_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_4_valid : leaf_relativeHlawka330Band3Box0970_4.Valid model_relativeHlawka330Band3Box0970 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0970_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_5_valid : leaf_relativeHlawka330Band3Box0970_5.Valid model_relativeHlawka330Band3Box0970 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0970_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_6_valid : leaf_relativeHlawka330Band3Box0970_6.Valid model_relativeHlawka330Band3Box0970 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band3Box0970_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_7_valid : leaf_relativeHlawka330Band3Box0970_7.Valid model_relativeHlawka330Band3Box0970 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0970_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_8_valid : leaf_relativeHlawka330Band3Box0970_8.Valid model_relativeHlawka330Band3Box0970 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0970_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_9_valid : leaf_relativeHlawka330Band3Box0970_9.Valid model_relativeHlawka330Band3Box0970 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0970_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0970_10_valid : leaf_relativeHlawka330Band3Box0970_10.Valid model_relativeHlawka330Band3Box0970 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0970) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0970_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0970 : tree_relativeHlawka330Band3Box0970.Valid model_relativeHlawka330Band3Box0970 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0970_0_valid,leaf_relativeHlawka330Band3Box0970_1_valid⟩,leaf_relativeHlawka330Band3Box0970_2_valid⟩,leaf_relativeHlawka330Band3Box0970_3_valid⟩,leaf_relativeHlawka330Band3Box0970_4_valid⟩,leaf_relativeHlawka330Band3Box0970_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0970_6_valid,leaf_relativeHlawka330Band3Box0970_7_valid⟩,leaf_relativeHlawka330Band3Box0970_8_valid⟩,leaf_relativeHlawka330Band3Box0970_9_valid⟩,leaf_relativeHlawka330Band3Box0970_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0970 (p : ℝ) (hpa : (1119/320 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0970.orders model_relativeHlawka330Band3Box0970.signs := by
    simpa only [model_relativeHlawka330Band3Box0970,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0970.orders model_relativeHlawka330Band3Box0970.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0970.orders model_relativeHlawka330Band3Box0970.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0970.caps j).Valid (1119/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0970_0_valid
    · exact cap_relativeHlawka330Band3Box0970_1_valid
    · exact cap_relativeHlawka330Band3Box0970_2_valid
    · exact cap_relativeHlawka330Band3Box0970_3_valid
    · exact cap_relativeHlawka330Band3Box0970_4_valid
    · exact cap_relativeHlawka330Band3Box0970_5_valid
    · exact cap_relativeHlawka330Band3Box0970_6_valid
    · exact cap_relativeHlawka330Band3Box0970_7_valid
  have hExtra : model_relativeHlawka330Band3Box0970.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0970.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0970,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0970.signs i (model_relativeHlawka330Band3Box0970.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0970 p (1119/320 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0970,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0970 valid_relativeHlawka330Band3Box0970
private def cap_relativeHlawka330Band3Box0971_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000149/2000000000000:ℚ),(28169/100000000:ℚ),(19871/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0971_0_valid : cap_relativeHlawka330Band3Box0971_0.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0971_0) (p:=(1119/320:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0971_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(289767/100000000:ℚ),(158961/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0971_2_valid : cap_relativeHlawka330Band3Box0971_2.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0971_2) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0971_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999673002649/2000000000000:ℚ),(289767/100000000:ℚ),(3521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0971_3_valid : cap_relativeHlawka330Band3Box0971_3.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0971_3) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0971_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1599476829/1600000000:ℚ),(144877/50000000:ℚ),(144877/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0971_4_valid : cap_relativeHlawka330Band3Box0971_4.Valid (1119/320 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0971_4) (p:=(1119/320:ℚ)) (caps:=![⟨(38478927/625000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(38478927/625000000000:ℚ),(6950358431/10000000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(38478927/625000000000:ℚ)⟩,⟨(6950358431/10000000000000:ℚ),(6950358431/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0971 : ChartReplay 128 121 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 711795507261590651872801373865496163555860336884562901997002319600544530158978309606608686543538047496389114946538978923320830485293585885240322957509594720793889974669475663308776791994584661498459109575612806037614233447130166501851345734670980433722371171605765661286182292285404653640600702462349155018311427946718097387078732905817496618769860083860425933007243677020405360805611928765073377062283409844175853032123729977499832640051314360274043103425650724085094735347746772422435614284217829880851204594704247387744236364850895050382953716832133088457594382110021443088358926835569885659904217015386044135201586450091708596723021841452442889877393861981104869973666704157937415786203789704304047063037691189061134682274070789724569856304319674460920624563797398101551140541558902666472681775299052198299836633794425231682782194701772726308352911408657367104039060455375666624730815146731920522479662819990130871513319115718087582996024435987467557148841794243612285116959944347629737751617179548049661665250380179053819021614492667795542242450513024482498783193634695074611760672228393025193579408914437725851553414699072479277893409117735933040450471915321197344147409812790836406195279193939960023678471134401961999738921969332285869536304308284194233931558357689214534697718678908767003263435703808267217611605328823103776047927585511022912771568359549108909908563718080298180895650978061873910214538961309455070874884887887262069727971070738961292901934820178199401168743936946418568713444028622538094642998305890230918023981130389673412672276681083228532751810027434404945568946330242596686974739544935263556411105995689413479167319309252157935712442266107247422037066137769349752584503824270055727770019409049274020619830192997358927555572833593525511971167480137833641424969144856697159672741458062441592413926369299906174335407308443684058709854120715023111892770181423606008399978302826152334385157272926000084545568313310582689318554931011512754636871919332474364236299786325436843368196427494409165034622082552660430663316665665165351143038444597543324603610530574629129193359141156119667614184611073145673122364760919855284439325695086283264113786206365122995746691800193981932247891215771144225606858304775011785740075879293774745798557176085687675244137272172265814004849665898355934682572000085580716185629763433411094764251339903253189371873583941561063117290438837790836206248858868431466856700721199251468184278833459317304452473908466264885261967001270719335353020272437580821050869833038433010452611928424270704056135567318519768795759082181659510906983573362327433822524449041404717860464523764777739739691963710586185953739329624475252740384861637959138680137439440938431700779026115490281550241474416896128976067714384359858024373186332270762825535914786503242383381312196831937262835466710815347740814079789996161494534605922578537650675897909647346137067013009638964087903653329453239090276844104306542908093654674624794576778313123803827296634592546346918999828231703322157584592292807988125507310581383682760031071147375462999857339311131996112196677291205007874060663131661310427651878259192408407 j.val
  caps := ![cap_relativeHlawka330Band3Box0971_0,cap_relativeHlawka330Band3Box0970_0,cap_relativeHlawka330Band3Box0971_2,cap_relativeHlawka330Band3Box0971_3,cap_relativeHlawka330Band3Box0971_4,cap_relativeHlawka330Band3Box0970_1,cap_relativeHlawka330Band3Box0970_3,cap_relativeHlawka330Band3Box0970_4,cap_relativeHlawka330Band3Box0970_5,cap_relativeHlawka330Band3Box0970_7,cap_relativeHlawka330Band3Box0970_2,cap_relativeHlawka330Band3Box0970_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0971_0 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017416782972805570333615051977249681998864726526315674378314443643276345248825871426433700470957753238272073696957290305358410438198614382371016278212882418491141000477898095619307400808182618366352701095620644647179435099499947578279381407428737 (-4962017300651785704851427/1072375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_1 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017057100897401241451054598583311500289063502546183845407666411279690471146696538229857829304658713987337229678440423470175190898193192645107231695045078857764143843435142182333905300383904864875211803087017788982140294549639774933670788888600834 (-9923146113855825830931609/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_2 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4016957210915564971774664917193698876747366216888954373555727309706474214995289993440455032206579071723560485862425256409682564075843945162096034147512040460620073676832440989418213973786895781515553430587806368965559175807379935970119396053295362 (-1984579883401023154860751/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_3 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017431291113583636652585127638371106909777211944428905979470180712876088552160692597418477747328700261100137879891271812770749803980587503545613854935330019563687101925452267776841516143839161203072946065205311238732423794324680448588285505499267 (-1984814120156897861372253/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_4 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4016740474399565012984822691186203950860981326263100823958556356159723042347019114827179065210341408230280805325759642490749494013253134575210822046672967561365101600390922617961284323678724387567742570196440902456486367209866938430606842363453700 (-992236402912610722863251/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_5 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017390423478251018996651081029342786646845275604724721021498340096608137313683289444369594766420773556252516375124014756368183174649583326576958543798632967599593620122828180504093347375287424391207542976713917608459526120285369833777410730172676 (-1984793885130495217699501/428950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_6 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017478514200172606923355823096043589615513433957486841769805051684268513867605276961089457277560962746761847519846076577737191847277477301194396995773951697679961860826041217649346383481144418854429979479837421723812326957386655827961405532086532 (-1587869914168281732837/343160000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_7 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4014238666640665774939113511550701174785729587988828446961785738342828544407978913712338929034005197917795311698981804709530839068993710796366941979720780920111516159607113819732484037527381882626640933887530716216249291020002460087335618058985729 (-9916183821674519739820263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_8 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017093358225880324012679049655753829101022689536621872459570254951222764059542683268304250670029329457620841477360893800237070567022587264755914391164948307766172904034341214570129424188939730961709789917840701813578160528181487566964458635206913 (-9923235698738616673270263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_9 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4014028025106608350715096193454084025014924784863986892277227121294924317233542162386537514012861152918400078947131036736571525583540788239936698192870518459566244406412470285440121693942655855676870183683259759583702251219435018755005551316640001 (-9915663877479000972255729/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_10 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017270503406184905973150205976843623604678801348815421918455726356181388108206713981123277388124212336892879355011596944254267964010109848070936997897279120952437992841886743016965101340578018168357957482420743580905990573142670212383252780937344 (-9923673328949614318195263/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_11 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4016804888460864201066383228178885357183091724712875635438444273958772360489348470971398329036096324178299308547538531532868361421968109314811006783393624354422645586348091753887892924636568583777455418818402075059260981838600132654838835393839232 (-1240315371926234700094833/268093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_12 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4015438779003927540928367848198255752675817225899296147336425934928937014560550419671951916720931804167238106205205908721821911077321341064490187308317753082659132822930609780796459624920039802212672579713285961234690418011186776672716831386312966 (-9919148496396447720780729/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_13 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017203745121062101494081264763712550024249549107999470165657164197802217594831896295007280149283632307906644888757121467188380148270420605373139602300927915614295182244993282277582657450552470212792564653973903147628986130591733259209529846210817 (-9923508362191958828716269/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_14 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017207886583150793014977486593872612199472627786449514971168553771866633520963355574777316952292391209227988548415962056172320298416969043847198328707344430975580370474491655257337459715230428908319550093385831691245451649118058913566866565046534 (-992351860277105960782967/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_15 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4016725262991639572791663192767121090026391315096980935721514446480831000812855793627079927166487344534337234060501787866284857838981229576537671972755008903470147240294818436318447859120518267075707861600850120334547702095658890364812019278401666 (-992232659934542186365467/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_16 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4012985679006705877782217065217731282217129635167738038444017283709970151374851701854944338835949310860684179849199252773480888097097395879064404835170387898846951847893463333727814243176932901343845608117328287420537233579293085868198905861861506 (-619568037738047453947821/134046875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_17 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4017196790590384031358785024092227092614330027755147266349021699277386583735008760227228367257919023383746132696742116931912366793753620031270179706802596649037015384822376971940821053199602021026593482018519199649470821129016935530702465340575874 (-992349114028340401682967/214475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_18 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4015852742884325125510724425984340769619752934351531029490690147590496653510279511328060004674482870575415319401997442049423986713908162320873231291114735408843599552132493940947516738952793023486676032598706450310362555947848467110220860817707138 (-9920171113799967592343071/2144750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0971_19 : ReplayLeaf 121 12 := (decodeReplayLeaf 16 4016887691655715371291604434977312751587983409143981185278560821726265324482245671283392364112389988586200383985252692619753446736525362932469428771437901474978431159110699090264591682726377629284403767806563702379434847210123576019502512230179083 (-9922727586961717577866269/2144750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0971 : ChartTree 121 12 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0971_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band3Box0971_1)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka330Band3Box0971_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka330Band3Box0971_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka330Band3Box0971_4)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka330Band3Box0971_5)
                          (.leaf leaf_relativeHlawka330Band3Box0971_6)))))))
              (.leaf leaf_relativeHlawka330Band3Box0971_7))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0971_8)
              (.leaf leaf_relativeHlawka330Band3Box0971_9)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0971_10)
              (.leaf leaf_relativeHlawka330Band3Box0971_11))
            (.leaf leaf_relativeHlawka330Band3Box0971_12)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0971_13)
          (.leaf leaf_relativeHlawka330Band3Box0971_14)))
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band3Box0971_15)
            (.leaf leaf_relativeHlawka330Band3Box0971_16))
          (.leaf leaf_relativeHlawka330Band3Box0971_17))
        (.leaf leaf_relativeHlawka330Band3Box0971_18)))
    (.leaf leaf_relativeHlawka330Band3Box0971_19)

private def supportIndex_relativeHlawka330Band3Box0971 {n : ℕ} (start : ℕ) (h : start+n≤121)
    (j : Fin n) : Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0971_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0971.support (supportIndex_relativeHlawka330Band3Box0971 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0971_through121 : ∀ j : Fin 57, ((model_relativeHlawka330Band3Box0971.support (supportIndex_relativeHlawka330Band3Box0971 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0971 : ∀ j, ((model_relativeHlawka330Band3Box0971.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0971 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0971_through64 a
    rwa [hEq] at hValid
  by_cases ht121 : j.val<121
  · let a : Fin 57 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0971 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0971_through121 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0971_0_valid : leaf_relativeHlawka330Band3Box0971_0.Valid model_relativeHlawka330Band3Box0971 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0971_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_1_valid : leaf_relativeHlawka330Band3Box0971_1.Valid model_relativeHlawka330Band3Box0971 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0971_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_2_valid : leaf_relativeHlawka330Band3Box0971_2.Valid model_relativeHlawka330Band3Box0971 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0971_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_3_valid : leaf_relativeHlawka330Band3Box0971_3.Valid model_relativeHlawka330Band3Box0971 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka330Band3Box0971_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_4_valid : leaf_relativeHlawka330Band3Box0971_4.Valid model_relativeHlawka330Band3Box0971 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0971_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_5_valid : leaf_relativeHlawka330Band3Box0971_5.Valid model_relativeHlawka330Band3Box0971 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band3Box0971_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_6_valid : leaf_relativeHlawka330Band3Box0971_6.Valid model_relativeHlawka330Band3Box0971 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0971_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_7_valid : leaf_relativeHlawka330Band3Box0971_7.Valid model_relativeHlawka330Band3Box0971 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0971_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_8_valid : leaf_relativeHlawka330Band3Box0971_8.Valid model_relativeHlawka330Band3Box0971 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0971_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_9_valid : leaf_relativeHlawka330Band3Box0971_9.Valid model_relativeHlawka330Band3Box0971 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0971_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_10_valid : leaf_relativeHlawka330Band3Box0971_10.Valid model_relativeHlawka330Band3Box0971 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0971_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_11_valid : leaf_relativeHlawka330Band3Box0971_11.Valid model_relativeHlawka330Band3Box0971 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0971_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_12_valid : leaf_relativeHlawka330Band3Box0971_12.Valid model_relativeHlawka330Band3Box0971 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0971_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_13_valid : leaf_relativeHlawka330Band3Box0971_13.Valid model_relativeHlawka330Band3Box0971 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0971_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_14_valid : leaf_relativeHlawka330Band3Box0971_14.Valid model_relativeHlawka330Band3Box0971 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0971_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_15_valid : leaf_relativeHlawka330Band3Box0971_15.Valid model_relativeHlawka330Band3Box0971 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band3Box0971_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_16_valid : leaf_relativeHlawka330Band3Box0971_16.Valid model_relativeHlawka330Band3Box0971 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0971_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_17_valid : leaf_relativeHlawka330Band3Box0971_17.Valid model_relativeHlawka330Band3Box0971 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0971_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_18_valid : leaf_relativeHlawka330Band3Box0971_18.Valid model_relativeHlawka330Band3Box0971 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0971_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0971_19_valid : leaf_relativeHlawka330Band3Box0971_19.Valid model_relativeHlawka330Band3Box0971 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0971) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band3Box0971_19 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0971 : tree_relativeHlawka330Band3Box0971.Valid model_relativeHlawka330Band3Box0971 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0971_0_valid,⟨leaf_relativeHlawka330Band3Box0971_1_valid,⟨leaf_relativeHlawka330Band3Box0971_2_valid,⟨leaf_relativeHlawka330Band3Box0971_3_valid,⟨leaf_relativeHlawka330Band3Box0971_4_valid,⟨leaf_relativeHlawka330Band3Box0971_5_valid,leaf_relativeHlawka330Band3Box0971_6_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka330Band3Box0971_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0971_8_valid,leaf_relativeHlawka330Band3Box0971_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0971_10_valid,leaf_relativeHlawka330Band3Box0971_11_valid⟩,leaf_relativeHlawka330Band3Box0971_12_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0971_13_valid,leaf_relativeHlawka330Band3Box0971_14_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0971_15_valid,leaf_relativeHlawka330Band3Box0971_16_valid⟩,leaf_relativeHlawka330Band3Box0971_17_valid⟩,leaf_relativeHlawka330Band3Box0971_18_valid⟩⟩,leaf_relativeHlawka330Band3Box0971_19_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0971 (p : ℝ) (hpa : (1119/320 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0971.orders model_relativeHlawka330Band3Box0971.signs := by
    simpa only [model_relativeHlawka330Band3Box0971,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0971.orders model_relativeHlawka330Band3Box0971.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0971.orders model_relativeHlawka330Band3Box0971.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0971.caps j).Valid (1119/320 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0971_0_valid
    · exact cap_relativeHlawka330Band3Box0970_0_valid
    · exact cap_relativeHlawka330Band3Box0971_2_valid
    · exact cap_relativeHlawka330Band3Box0971_3_valid
    · exact cap_relativeHlawka330Band3Box0971_4_valid
    · exact cap_relativeHlawka330Band3Box0970_1_valid
    · exact cap_relativeHlawka330Band3Box0970_3_valid
    · exact cap_relativeHlawka330Band3Box0970_4_valid
    · exact cap_relativeHlawka330Band3Box0970_5_valid
    · exact cap_relativeHlawka330Band3Box0970_7_valid
    · exact cap_relativeHlawka330Band3Box0970_2_valid
    · exact cap_relativeHlawka330Band3Box0970_6_valid
  have hExtra : model_relativeHlawka330Band3Box0971.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0971.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0971,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0971.signs i (model_relativeHlawka330Band3Box0971.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0971 p (1119/320 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0971,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0971 valid_relativeHlawka330Band3Box0971
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (1119/320 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (3271732387/2573700000 : ℝ) (4495495803/2144750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0970 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0971 p ha hb X h he ht

#print axioms solution
