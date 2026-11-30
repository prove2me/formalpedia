-- Prove2me | solution 1 for Hlawka330.b2r60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:31:55.938185+00:00
-- url     : https://prove2.me/submissions/e97a9095-463a-4f18-85f8-9d92b27bdf6b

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

def gridExponentsRelative551d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220890394068, 10220890394071), (10443175832876, 10443175832879), (10666843789048, 10666843789051),
  (10891882033598, 10891882033601), (11118278624518, 11118278624521), (11346021895974, 11346021895977), (11575100448050, 11575100448053),
  (11805503137018, 11805503137021), (12037219066088, 12037219066091), (12270237576623, 12270237576626), (12504548239772, 12504548239775),
  (12740140848513, 12740140848516), (12977005410069, 12977005410072), (13215132138677, 13215132138680), (13454511448695, 13454511448698),
  (13695133948024, 13695133948027), (13936990431816, 13936990431819), (14180071876477, 14180071876480), (14424369433919, 14424369433922),
  (14669874426071, 14669874426074), (14916578339622, 14916578339625), (15164472820984, 15164472820987), (15413549671470, 15413549671473),
  (15663800842671, 15663800842674), (15915218432019, 15915218432022), (16167794678530, 16167794678533), (16421521958724, 16421521958727),
  (16676392782695, 16676392782698), (16932399790345, 16932399790348), (17189535747757, 17189535747760), (17447793543710, 17447793543713),
  (17707166186329, 17707166186332), (17967646799848, 17967646799851), (18229228621514, 18229228621517), (18491904998581, 18491904998584),
  (18755669385434, 18755669385437), (19020515340803, 19020515340806), (19286436525084, 19286436525087), (19553426697745, 19553426697748),
  (19821479714836, 19821479714839), (20090589526576, 20090589526579), (20360750175022, 20360750175025), (20631955791822, 20631955791825),
  (20904200596043, 20904200596046), (21177478892066, 21177478892069), (21451785067558, 21451785067561), (21727113591503, 21727113591506),
  (22003459012305, 22003459012308), (22280815955942, 22280815955945), (22559179124189, 22559179124192), (22838543292889, 22838543292892),
  (23118903310282, 23118903310285), (23400254095387, 23400254095390), (23682590636428, 23682590636431), (23965907989317, 23965907989320),
  (24250201276172, 24250201276175), (24535465683890, 24535465683893), (24821696462755, 24821696462758), (25108888925090, 25108888925093),
  (25397038443947, 25397038443950), (25686140451840, 25686140451843), (25976190439505, 25976190439508), (26267183954705, 26267183954708),
  (26559116601062, 26559116601065)
]

def supportGridRelative551d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative551d160n64[i.val]!⟩

theorem supportGridValidRelative551d160n64 : supportGridRelative551d160n64.Valid (551/391:ℚ) (551/391:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (55/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55852736861/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1531609855869/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305852736861/250000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305852736861/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(55/16:ℚ)) ⟨305852736861, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13765719330309/10000000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13765719330309/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(55/16:ℚ)) ⟨13765719330309, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (55/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2336333/1870000:ℚ),(397812093/187000000:ℚ),(361943/500000:ℚ),(55852736861/250000000000:ℚ),(1531609855869/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0600_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(33783/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_0_valid : cap_relativeHlawka330Band2Box0600_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_1_valid : cap_relativeHlawka330Band2Box0600_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_1) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4999067651649/5000000000000:ℚ),(66427/20000000:ℚ),(3659/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_2_valid : cap_relativeHlawka330Band2Box0600_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_2) (p:=(55/16:ℚ)) (caps:=![⟨(725834421/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(725834421/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_3_valid : cap_relativeHlawka330Band2Box0600_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_4_valid : cap_relativeHlawka330Band2Box0600_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_4) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_5_valid : cap_relativeHlawka330Band2Box0600_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_5) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_6_valid : cap_relativeHlawka330Band2Box0600_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_6) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_7_valid : cap_relativeHlawka330Band2Box0600_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_7) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(988391/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_8_valid : cap_relativeHlawka330Band2Box0600_8.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_8) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0600_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0600_9_valid : cap_relativeHlawka330Band2Box0600_9.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0600_9) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0600 : ChartReplay 64 80 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative551d160n64 (by decide) (551/391:ℚ) 3231743633405390979548112864909042699544514344931893680045470487636980097257988379851265319175415727950192897824691711500867554920526520662769280048892642197020074083116940379156033703401997058678529591856121293856219360882056967537435042983911490353976753000822855198937338686768762853975316074570885083068351536242112545265932799620224763480141286341557640374727866900641027197998645094244178662801272534475923279321797584697801622129912521114561537404157172023730728959998742783589861809102599607941811380954324090199404199449992237722577911500640819067051090910215224392465078025707456280514243957265311114510182959200990593753722211781684280116818649849417009107632334148049807911612044549505363390464011721931605409958516479230371278784878432433302760701219395096499826977866815393469102678231934280632409071262706345792897699326561786125789704742403247280629836680524258321279581807001300545360528649024747214351377336581403205224113663972254341128396376830783800515178088192136754951344836768253169379271731441160047428771206221727657764486665597930449014355220975531130662663149049271708385399823031059072846778467127338515154913967002840123351124923556311407163955665244853332911785133923568022549059043183606204917656317260548763522008463529793785947908067435832733853970781360421070663480937746787216548431390359053483787750794880297225715752248420851630840128087587019615464653805137294045841664177079210160979808883928887981487968585516124998675039942797961901485353411761673906331176768440337145495977689051668503895555813567113072179543293365646679434568226025307440195578072968653199168261046082506045453540887903733516143592282566769794020548447226126556807206401631900709363764397814741422057242212718330800390675977894491513468009556547369823289064682255183610277767558258629439687624606813480567877688087577809910376082273870611061544053120096192873188603577359857754884502695433023611814057405343923615112952651773568931430377038910660262382832651682540620693574903472709342857686541206999600549854878743930146275411965878197530975738461109985049468 j.val
  caps := ![cap_relativeHlawka330Band2Box0600_0,cap_relativeHlawka330Band2Box0600_1,cap_relativeHlawka330Band2Box0600_2,cap_relativeHlawka330Band2Box0600_3,cap_relativeHlawka330Band2Box0600_4,cap_relativeHlawka330Band2Box0600_5,cap_relativeHlawka330Band2Box0600_6,cap_relativeHlawka330Band2Box0600_7,cap_relativeHlawka330Band2Box0600_8,cap_relativeHlawka330Band2Box0600_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0600_0 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3902820365070126910433627995228931205458274023040281640529939299522811629432346317452786080287677675281242547960987985366771749173055033289562769555790105510441736404087585754017090177272305210654450553670819748205740084073778182176492309334114433 (-105073908199133574931299/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_1 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3903755423859681660622208503982026615786673469138964295962545453364000744750677888737273763189781486150465986878838200028953340073150341596653195127421601553593257953862349143245582710262247598949121634679512106631146882376120450593814551650083074 (-105099082471895930543799/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_2 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3898645458721065181527583241078906258369397260836527488934092455617015436406346460738822513826064290061012109433903512902013508719459375988711436130803229150617696831532661001409481525517205911475171810971582410447409532882768575090427930357506305 (-209923021760943445365483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_3 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3903787357397551455124033567293325480911432849566058867824196463351707007085427692260052951964099183538049820102209959261756516064830710128892473701904392778219866596816512413971400345859856292958148707092043416865224008191196826052902839771439361 (-210199883462686901119617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_4 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3902873214293893892262741396554940834503378802892857809537708012095089877678648023671960587392827036639508553854544209898560614778233005756990187564357966510726662769415616715015984093922347073081043212113200228380414442986795103435404325530321024 (-105075331041898829772933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_5 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3902177500756775407586485286941643281814325386712430549200956330687405268614913268281956762475946514136440557592144828949789286740585697589015119732510233429747373203617615386558707820929985917999548938440178659398584203266438361617953897997152384 (-26264150465404917455421/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_6 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3900073820343996150965037402706740315151542276322465310138375045661710589564410180789754074120785498214043059807240805709308670027886566152403970017349288284913391705219610486451326929683632953849613442032828962876229786231316404759681601906385157 (-26249991463061545786671/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_7 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3903565385448344191115174851671380391587957488288808911609534697831807271895481139698675480159245061503291922354231511024990601220003425804636613437267229042648320005357778425946940567729186173181345800529875386223719121418117198396010049197023494 (-6568372917402829215831/1460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_8 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3902637046767085538523490164444458482428768445919922889794370852573002221200652558126957717657147577520119805607907853621116579356911951186413735868873074199860421307127520450521432805033042996101583351278251393874851457238962604075950402258313478 (-210137944428446969351709/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_9 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3903766780321762881979803407723649600991764752127278210997441184439681706025571263525733286707848609018405163269928924590528770841333316005190854698913607577856229292847672138132954175498654155050898435776735510993265027386612406806892791693541506 (-105099386506043520142863/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_10 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3899874587365882499296714199046128246975670222135058600519223738511364158669480796363925782119259688411613731548071916785150768364205111499953972115030165706485206990395128994065283877277526123718531267020349523002827854064686765798683432466976898 (-104994600538116316408659/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0600_11 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3899077447077977366546454074104867810872549014352081815666536988450748651701166068286478060815282639802856665030454433254276224881801181566176329269257479313906024627292167439606964182451128791477834232747216820265037259287402947076668109816762498 (-209946276861714303780843/46750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0600 : ChartTree 80 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0600_0)
                (.leaf leaf_relativeHlawka330Band2Box0600_1))
              (.leaf leaf_relativeHlawka330Band2Box0600_2))
            (.leaf leaf_relativeHlawka330Band2Box0600_3))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0600_4)
              (.leaf leaf_relativeHlawka330Band2Box0600_5))
            (.leaf leaf_relativeHlawka330Band2Box0600_6)))
        (.leaf leaf_relativeHlawka330Band2Box0600_7))
      (.leaf leaf_relativeHlawka330Band2Box0600_8))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band2Box0600_9)
        (.leaf leaf_relativeHlawka330Band2Box0600_10))
      (.leaf leaf_relativeHlawka330Band2Box0600_11))

private def supportIndex_relativeHlawka330Band2Box0600 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0600_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0600.support (supportIndex_relativeHlawka330Band2Box0600 0 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0600_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0600.support (supportIndex_relativeHlawka330Band2Box0600 64 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0600 : ∀ j, ((model_relativeHlawka330Band2Box0600.support j).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0600 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0600_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0600 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0600_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0600_0_valid : leaf_relativeHlawka330Band2Box0600_0.Valid model_relativeHlawka330Band2Box0600 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0600_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_1_valid : leaf_relativeHlawka330Band2Box0600_1.Valid model_relativeHlawka330Band2Box0600 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0600_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_2_valid : leaf_relativeHlawka330Band2Box0600_2.Valid model_relativeHlawka330Band2Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0600_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_3_valid : leaf_relativeHlawka330Band2Box0600_3.Valid model_relativeHlawka330Band2Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0600_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_4_valid : leaf_relativeHlawka330Band2Box0600_4.Valid model_relativeHlawka330Band2Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0600_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_5_valid : leaf_relativeHlawka330Band2Box0600_5.Valid model_relativeHlawka330Band2Box0600 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0600_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_6_valid : leaf_relativeHlawka330Band2Box0600_6.Valid model_relativeHlawka330Band2Box0600 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0600_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_7_valid : leaf_relativeHlawka330Band2Box0600_7.Valid model_relativeHlawka330Band2Box0600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0600_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_8_valid : leaf_relativeHlawka330Band2Box0600_8.Valid model_relativeHlawka330Band2Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0600_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_9_valid : leaf_relativeHlawka330Band2Box0600_9.Valid model_relativeHlawka330Band2Box0600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0600_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_10_valid : leaf_relativeHlawka330Band2Box0600_10.Valid model_relativeHlawka330Band2Box0600 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0600_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0600_11_valid : leaf_relativeHlawka330Band2Box0600_11.Valid model_relativeHlawka330Band2Box0600 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0600) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0600_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0600 : tree_relativeHlawka330Band2Box0600.Valid model_relativeHlawka330Band2Box0600 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0600_0_valid,leaf_relativeHlawka330Band2Box0600_1_valid⟩,leaf_relativeHlawka330Band2Box0600_2_valid⟩,leaf_relativeHlawka330Band2Box0600_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0600_4_valid,leaf_relativeHlawka330Band2Box0600_5_valid⟩,leaf_relativeHlawka330Band2Box0600_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0600_7_valid⟩,leaf_relativeHlawka330Band2Box0600_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0600_9_valid,leaf_relativeHlawka330Band2Box0600_10_valid⟩,leaf_relativeHlawka330Band2Box0600_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0600 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(551/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0600.orders model_relativeHlawka330Band2Box0600.signs := by
    simpa only [model_relativeHlawka330Band2Box0600,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0600.orders model_relativeHlawka330Band2Box0600.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0600.orders model_relativeHlawka330Band2Box0600.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0600.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0600_0_valid
    · exact cap_relativeHlawka330Band2Box0600_1_valid
    · exact cap_relativeHlawka330Band2Box0600_2_valid
    · exact cap_relativeHlawka330Band2Box0600_3_valid
    · exact cap_relativeHlawka330Band2Box0600_4_valid
    · exact cap_relativeHlawka330Band2Box0600_5_valid
    · exact cap_relativeHlawka330Band2Box0600_6_valid
    · exact cap_relativeHlawka330Band2Box0600_7_valid
    · exact cap_relativeHlawka330Band2Box0600_8_valid
    · exact cap_relativeHlawka330Band2Box0600_9_valid
  have hExtra : model_relativeHlawka330Band2Box0600.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0600.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0600,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0600.signs i (model_relativeHlawka330Band2Box0600.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0600 p (55/16 : ℝ) (551/160:ℚ) (551/391:ℚ) supportGridRelative551d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative551d160n64,support_relativeHlawka330Band2Box0600,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0600 valid_relativeHlawka330Band2Box0600
private def model_relativeHlawka330Band2Box0601 : ChartReplay 64 53 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative551d160n64 (by decide) (551/391:ℚ) 3684688758848111329826808809470409282458158619981412800036921415036122002156411969368678805371071509746501177924429403294903277274921399046349472638662819483693965437257159583642298521260119006337374976935148640835731466777732794270260219381129836145015581127718843568474979430148623287535285215044792482761021793035960744883201340993024760366206921597343599611045795484583688622681820332796056778261579289383312301918629516475914789122828228184672717851442192318710182280189402365046094898341765361349360004877328867794668834560781805896410242953716113744960390137107973503001728263312876954933378005671062619796307015095834859436621983408867365138498595052882198268023675565997866643749265292692525946545920413541453802003328808611667997769518680653403743267311810356608657860854304018333959041622447649010631453314584002240857867681823531317118297299741631740769549598883879701204480297293898671486502739855095723189932935616117932207259143443631072368578861501984723947007264417614866769394957035526145349048583928661648983147261650565497013718541472674248901886733203193984596608331821510164843847739588018546652300505256202195434147417462058020728637170751209800386066013017507913220869859711785233336402104883824657112332298059047001162252652352980631759674118925926240266949743766383272354076407946063250940184234858142057048313820361836408343282177443327919904585 j.val
  caps := ![cap_relativeHlawka330Band2Box0600_1,cap_relativeHlawka330Band2Box0600_3,cap_relativeHlawka330Band2Box0600_5,cap_relativeHlawka330Band2Box0600_4,cap_relativeHlawka330Band2Box0600_6,cap_relativeHlawka330Band2Box0600_7,cap_relativeHlawka330Band2Box0600_9,cap_relativeHlawka330Band2Box0600_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0601_0 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3903687779978891418557734943069129597371047065271322375657186127170578067672954951352638957971565952240009908663503756437248800098234496619860208248302661574004170672401957500068197911282474821694938350587994675574195638893306160699041914411262208 (-105097261837040971156299/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_1 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3897336548325436411917723769085041049894372801131858394093227036092283790744059532000048255091777816742965805843073846871359615089547569409652130535118745815811148901025980855585977664047729190645373685276893137253930215501173647635570025930662144 (-209852540789343814740483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_2 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3903601512542166412859718645044934607500938367444471898552472300839497197035389595953996784725813984379151370728597099958143566483519023798325691163842006310565742440039452045382672492247820363716454279570618893239646671501932583739449069383688448 (-210189877342087829190483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_3 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3903624902686544364089648798025444588475701778679612399995294964769662988003556792286654390142295998939839008891446808681131046461139675362325183840010830326429796888388967910241388343052926146842364939022056292046351513653331616297125947120455808 (-210191142218776475640483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_4 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3901683807219428895556899450437883723627139171602813004260541968453578415351596102482857471629422004027012534722957830891527083175700664781832392217000594201419412340240917742368185222445658623719007708032958537467528571371141158422601066954072324 (-105043309375031071638729/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_5 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3903761701170144086777177734298802457944516332643866882635837373686402731108801061475708509802676801810105994341023494368165736184075005678921927293852916592452407653428665358492567941990511747475121613071220959534665233536852693315200202302541954 (-105099252940629776472933/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_6 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3898553018161603110032723876612754772489426146847657401840282014852352291686501964621201973741711445870175189484222610534131269167348785966856266069803847063123104625450301182633265286516720575925262239194852719319645237586453703922763610472001666 (-104959020592996189446159/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0601_7 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3903041529564461146179775993938896755374133345266097317319231523350568360298933012653623202748384075034666557422872657753262890600210718401897544667027550413165156884109619889268780397006257156010968345863634573772966578495215756157331159928774919 (-656749140543747311253/146093750000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0601 : ChartTree 53 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 0 false
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0601_0)
              (.leaf leaf_relativeHlawka330Band2Box0601_1))
            (.leaf leaf_relativeHlawka330Band2Box0601_2))
          (.leaf leaf_relativeHlawka330Band2Box0601_3))
        (.leaf leaf_relativeHlawka330Band2Box0601_4))
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band2Box0601_5)
        (.leaf leaf_relativeHlawka330Band2Box0601_6)))
    (.leaf leaf_relativeHlawka330Band2Box0601_7)

private theorem support_relativeHlawka330Band2Box0601 : ∀ j, ((model_relativeHlawka330Band2Box0601.support j).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0601_0_valid : leaf_relativeHlawka330Band2Box0601_0.Valid model_relativeHlawka330Band2Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0601_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_1_valid : leaf_relativeHlawka330Band2Box0601_1.Valid model_relativeHlawka330Band2Box0601 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0601_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_2_valid : leaf_relativeHlawka330Band2Box0601_2.Valid model_relativeHlawka330Band2Box0601 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0601_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_3_valid : leaf_relativeHlawka330Band2Box0601_3.Valid model_relativeHlawka330Band2Box0601 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0601_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_4_valid : leaf_relativeHlawka330Band2Box0601_4.Valid model_relativeHlawka330Band2Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0601_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_5_valid : leaf_relativeHlawka330Band2Box0601_5.Valid model_relativeHlawka330Band2Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0601_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_6_valid : leaf_relativeHlawka330Band2Box0601_6.Valid model_relativeHlawka330Band2Box0601 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0601_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0601_7_valid : leaf_relativeHlawka330Band2Box0601_7.Valid model_relativeHlawka330Band2Box0601 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0601) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0601_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0601 : tree_relativeHlawka330Band2Box0601.Valid model_relativeHlawka330Band2Box0601 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0601_0_valid,leaf_relativeHlawka330Band2Box0601_1_valid⟩,leaf_relativeHlawka330Band2Box0601_2_valid⟩,leaf_relativeHlawka330Band2Box0601_3_valid⟩,leaf_relativeHlawka330Band2Box0601_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0601_5_valid,leaf_relativeHlawka330Band2Box0601_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0601_7_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0601 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(551/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0601.orders model_relativeHlawka330Band2Box0601.signs := by
    simpa only [model_relativeHlawka330Band2Box0601,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0601.orders model_relativeHlawka330Band2Box0601.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0601.orders model_relativeHlawka330Band2Box0601.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0601.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0600_1_valid
    · exact cap_relativeHlawka330Band2Box0600_3_valid
    · exact cap_relativeHlawka330Band2Box0600_5_valid
    · exact cap_relativeHlawka330Band2Box0600_4_valid
    · exact cap_relativeHlawka330Band2Box0600_6_valid
    · exact cap_relativeHlawka330Band2Box0600_7_valid
    · exact cap_relativeHlawka330Band2Box0600_9_valid
    · exact cap_relativeHlawka330Band2Box0600_8_valid
  have hExtra : model_relativeHlawka330Band2Box0601.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0601.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0601,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0601.signs i (model_relativeHlawka330Band2Box0601.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0601 p (55/16 : ℝ) (551/160:ℚ) (551/391:ℚ) supportGridRelative551d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative551d160n64,support_relativeHlawka330Band2Box0601,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0601 valid_relativeHlawka330Band2Box0601
private def cap_relativeHlawka330Band2Box0602_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4989932107899/5000000000000:ℚ),(896911/50000000:ℚ),(6753/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0602_7_valid : cap_relativeHlawka330Band2Box0602_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0602_7) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0602_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9988443007703/10000000000000:ℚ),(1107519/100000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0602_8_valid : cap_relativeHlawka330Band2Box0602_8.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0602_8) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0602_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978001707703/10000000000000:ℚ),(179373/10000000:ℚ),(6639/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0602_9_valid : cap_relativeHlawka330Band2Box0602_9.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0602_9) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0602_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9962706646731/10000000000000:ℚ),(19841/800000:ℚ),(182549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0602_10_valid : cap_relativeHlawka330Band2Box0602_10.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0602_10) (p:=(55/16:ℚ)) (caps:=![⟨(3169143267/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3169143267/1000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0602_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0602_11_valid : cap_relativeHlawka330Band2Box0602_11.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0602_11) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0602 : ChartReplay 64 107 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative551d160n64 (by decide) (551/391:ℚ) 6801315908236259756723387520178369998266283050776646460152872333987004332867918337106022027933219340564693855963961537138000215345238446472631262534051609299921993876130501412503861032872360964846945596414285588790739781823743514801988456579649361306632635501199341822394739536195905215429093228248629462822113893564330649898657600448612757594424778444317919722208004875553699183585368372184636883375837932665921146370829468453665919543602943005811534569280036762748908405268308411265071196719391782461753784799671675545225542792803358747997951510862802215932473384618351883665425088478216294058035390450272757026188096268497781533724277475598564416887252879937915638789931688198602222343286223974195360735430299533594109279463099887936204106030092684795126129187980766672422272538184543819228471211293855471174040776433501948365663381402841285325094875814426847687630141992577053125677773856104621037454409869390592032189874634329342121070270324696410318249240672942704891706419929104816667832326963797837412177783701111419935616571155443462468732946871620556548191653386738346904696128420263779588959584796774530868250936255765204688716826035864575234930991005503512747765379379820088955643102534585015108759485056022560282641181943631579577690190086291393194981714005612103589555378436383373079135094877618295993106161863473611432236506868405828354637211459431739384958365360492063291097686830625386385101188230749375758176998587003165105032957742980179979710642581630858893133806642938531338165094291723322213289659813742764767437291154621685338557959737870986483311700564163122089543656170145473223471510263749419795603862662068581137651217316776515149558399430394620328613352134700454674464435108315458635406439682279961138678702814772297584774235140148483991253505216946129691767722014316323502565612001287177938937832248581022276290460638134314065858678202017684052771502659573115599963210617821762365005242473788287571975393401542815678324064307527522971141931891205960408272481049282230454301703344262617583537481777306239781980815488076940992259965919717281428697095003434452253136442594747780412546816333176097733392650203801779639421148579732068696664108563764035900788722622423888402549599886331568035997674620935731969796030580126358188878916355672917347391027887628912504953006283841580946156508960231004420386176217932525765315148210256719036797456826223560352569247061568307101772447111887514621509268733000920646898516587700241911069927192196732870705340221641551531029470559717246441179600002122351758648513312836398167185409567120083712839540311458337928646442343837844533192149816598607013786813610578821931569924359745135013828421639997413943472140751452822969236190557091416748235140582265242436023738437501805602925637508311944496999456738676047 j.val
  caps := ![cap_relativeHlawka330Band2Box0600_8,cap_relativeHlawka330Band2Box0600_6,cap_relativeHlawka330Band2Box0600_4,cap_relativeHlawka330Band2Box0600_9,cap_relativeHlawka330Band2Box0600_1,cap_relativeHlawka330Band2Box0600_5,cap_relativeHlawka330Band2Box0600_3,cap_relativeHlawka330Band2Box0602_7,cap_relativeHlawka330Band2Box0602_8,cap_relativeHlawka330Band2Box0602_9,cap_relativeHlawka330Band2Box0602_10,cap_relativeHlawka330Band2Box0602_11,cap_relativeHlawka330Band2Box0600_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0602_0 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3902800621496142276978428882542808900050468005337289455109909983294463448601809904368603954650988669392899638340413651530123545385706020198383712823618460866937254122070245908017202670134851321614708693232299574728440472978415152132646719351922944 (-210146757449878205870117/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_1 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3900085124712214723728116229071923858594134596982675042737955051077956942163759287104998602197945187248673158373473679908542673985837935776295354546797634519989151137179356156295686063437848484189355715732231785660324683056358005394352989472792832 (-210000535650854244251709/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_2 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903463489852791642060987403662817653535407305400308197698014583216845826486715506877051440233669686018025113761741767666954083680742153308319257684217282976616786548840764311735082046619304009137103601489116663065526074614444467660484030594785540 (-210182442949152519544617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_3 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3898793379244363403459064344433029599687570840740713759813559175861346389553709434565596030050593521650249052187059705029844961874633245711616179966420619984778942728920730010459752255330379418147607673561815251943175435572846438487729252516302978 (-26241372620788332567921/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_4 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903548689365331030565291147283620694253221014358940545814644712188342857938484677391096972804836598521254301414174795830280898857269272368964657719287704624833988428655278244101966155164421031677807089935593934492363498839988477058957507183485188 (-210187036008661468169617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_5 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903706664004140982285604755546802077535044321445146527495883723820634534571936496086688874412878410873634105539229355262633045999378094452972668361648236262881686554006562809920504508290261436867769398377418500293283381956800255319252523111915780 (-26274442300128178205421/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_6 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3902610504944010729849089499368256033900440287941456854490303602209359176854692099510420740107830506184397917747207684511278494609319434962398885945425320316870127375865727021906649058987184535857815149589899857876354335907940988270913884761071876 (-52534128807831539423661/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_7 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3899732892059183745495252888753642866924006454122962811422406295837288996333725695029431691599910936524438571250315582857952249434531278150914377210329039231462458446032041972156927685407441612905418427233849826286837547443296344151680176579149954 (-104990786253869618911251/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_8 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3902972635430965711156141533575475602646589498361390436052084870027930382999491837015855753795136114903104362966549093805804625099231426371126322445281807561775249136869624102264233817414809706298071174717745466781254480106995609244114535811883266 (-210156014242687257127983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_9 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903390558444931935049424874227471607917736361400809253748243708272393060329304517601492268748679401108071666481048867739199639340783136866434782082266022041974982186894542662375114190579182419581753360797248485840182413415724788150938458788438274 (-52544629520539740076467/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_10 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903257041874686161061360892889823920343710290762711555642685519687709086103783609722659253451013375252239280721359137788029112635893626617745667443882855541447463962257357965580102584027083288947111909969230744323208984131057862724807842293174400 (-210171327379094330630343/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_11 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3901971651858091787723658966559952746993912430759066342610098919821770309599151986173333741412439258170519606423183484423662989272090731871933969867895752292172732622633779237207930571936379958822712664289694374035798807317845689776966808718610560 (-210102118273563758067843/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_12 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3902509156334017644894631329426028633506453683234248253385720415266852004849727978192224597266335424057079558610243776157087059471253123391946089423204968753403130994172062817876489160634427900388866534807145634894176761599941679532003620900282626 (-26266382493191317749171/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_13 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903111387434418351418541088800713641714803310113997324289006176855299236353430665187639490014288567906496038694687170884265076529220041246886159390024738481988202126802613079410910614545146956314401288972514600424759077564515471694087000524562690 (-52540871834525378607717/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_14 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903664650303827165118651914268642995412692073878646660797925306495194375300283995118381877809452636338171950263870413818416423289810055806177544275955000505614967226124602768323017661125876839288190105563669205077530869537059574683340475591008514 (-105096638423476152642863/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0602_15 : ReplayLeaf 107 13 := (decodeReplayLeaf 16 3903726902469821864434512671904102826789599075699867190486709274778772896488103300984113404874813690728538636675157705615330784781340928475594539238227731021238837744070650610398809234750603102683140526060800652931286219853070024777246270588616832 (-105098314008098549603589/23375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0602 : ChartTree 107 13 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0602_0)
      (.leaf leaf_relativeHlawka330Band2Box0602_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0602_2)
              (.leaf leaf_relativeHlawka330Band2Box0602_3))
            (.split 0 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0602_4)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0602_5)
                  (.leaf leaf_relativeHlawka330Band2Box0602_6)))
              (.leaf leaf_relativeHlawka330Band2Box0602_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0602_8)
            (.leaf leaf_relativeHlawka330Band2Box0602_9)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0602_10)
          (.leaf leaf_relativeHlawka330Band2Box0602_11)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0602_12)
            (.leaf leaf_relativeHlawka330Band2Box0602_13))
          (.leaf leaf_relativeHlawka330Band2Box0602_14))
        (.leaf leaf_relativeHlawka330Band2Box0602_15)))

private def supportIndex_relativeHlawka330Band2Box0602 {n : ℕ} (start : ℕ) (h : start+n≤107)
    (j : Fin n) : Fin 107 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0602_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0602.support (supportIndex_relativeHlawka330Band2Box0602 0 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0602_through107 : ∀ j : Fin 43, ((model_relativeHlawka330Band2Box0602.support (supportIndex_relativeHlawka330Band2Box0602 64 (by decide) j)).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0602 : ∀ j, ((model_relativeHlawka330Band2Box0602.support j).witness).Valid supportGridRelative551d160n64 (551/391:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0602 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0602_through64 a
    rwa [hEq] at hValid
  by_cases ht107 : j.val<107
  · let a : Fin 43 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0602 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0602_through107 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0602_0_valid : leaf_relativeHlawka330Band2Box0602_0.Valid model_relativeHlawka330Band2Box0602 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0602_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_1_valid : leaf_relativeHlawka330Band2Box0602_1.Valid model_relativeHlawka330Band2Box0602 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0602_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_2_valid : leaf_relativeHlawka330Band2Box0602_2.Valid model_relativeHlawka330Band2Box0602 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0602_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_3_valid : leaf_relativeHlawka330Band2Box0602_3.Valid model_relativeHlawka330Band2Box0602 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0602_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_4_valid : leaf_relativeHlawka330Band2Box0602_4.Valid model_relativeHlawka330Band2Box0602 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0602_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_5_valid : leaf_relativeHlawka330Band2Box0602_5.Valid model_relativeHlawka330Band2Box0602 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0602_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_6_valid : leaf_relativeHlawka330Band2Box0602_6.Valid model_relativeHlawka330Band2Box0602 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0602_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_7_valid : leaf_relativeHlawka330Band2Box0602_7.Valid model_relativeHlawka330Band2Box0602 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0602_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_8_valid : leaf_relativeHlawka330Band2Box0602_8.Valid model_relativeHlawka330Band2Box0602 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0602_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_9_valid : leaf_relativeHlawka330Band2Box0602_9.Valid model_relativeHlawka330Band2Box0602 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0602_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_10_valid : leaf_relativeHlawka330Band2Box0602_10.Valid model_relativeHlawka330Band2Box0602 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0602_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_11_valid : leaf_relativeHlawka330Band2Box0602_11.Valid model_relativeHlawka330Band2Box0602 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0602_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_12_valid : leaf_relativeHlawka330Band2Box0602_12.Valid model_relativeHlawka330Band2Box0602 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0602_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_13_valid : leaf_relativeHlawka330Band2Box0602_13.Valid model_relativeHlawka330Band2Box0602 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0602_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_14_valid : leaf_relativeHlawka330Band2Box0602_14.Valid model_relativeHlawka330Band2Box0602 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0602_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0602_15_valid : leaf_relativeHlawka330Band2Box0602_15.Valid model_relativeHlawka330Band2Box0602 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0602) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0602_15 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0602 : tree_relativeHlawka330Band2Box0602.Valid model_relativeHlawka330Band2Box0602 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0602_0_valid,leaf_relativeHlawka330Band2Box0602_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0602_2_valid,leaf_relativeHlawka330Band2Box0602_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0602_4_valid,⟨leaf_relativeHlawka330Band2Box0602_5_valid,leaf_relativeHlawka330Band2Box0602_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0602_7_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0602_8_valid,leaf_relativeHlawka330Band2Box0602_9_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0602_10_valid,leaf_relativeHlawka330Band2Box0602_11_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0602_12_valid,leaf_relativeHlawka330Band2Box0602_13_valid⟩,leaf_relativeHlawka330Band2Box0602_14_valid⟩,leaf_relativeHlawka330Band2Box0602_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0602 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(551/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0602.orders model_relativeHlawka330Band2Box0602.signs := by
    simpa only [model_relativeHlawka330Band2Box0602,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0602.orders model_relativeHlawka330Band2Box0602.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0602.orders model_relativeHlawka330Band2Box0602.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0602.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0600_8_valid
    · exact cap_relativeHlawka330Band2Box0600_6_valid
    · exact cap_relativeHlawka330Band2Box0600_4_valid
    · exact cap_relativeHlawka330Band2Box0600_9_valid
    · exact cap_relativeHlawka330Band2Box0600_1_valid
    · exact cap_relativeHlawka330Band2Box0600_5_valid
    · exact cap_relativeHlawka330Band2Box0600_3_valid
    · exact cap_relativeHlawka330Band2Box0602_7_valid
    · exact cap_relativeHlawka330Band2Box0602_8_valid
    · exact cap_relativeHlawka330Band2Box0602_9_valid
    · exact cap_relativeHlawka330Band2Box0602_10_valid
    · exact cap_relativeHlawka330Band2Box0602_11_valid
    · exact cap_relativeHlawka330Band2Box0600_7_valid
  have hExtra : model_relativeHlawka330Band2Box0602.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0602.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0602,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0602.signs i (model_relativeHlawka330Band2Box0602.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0602 p (55/16 : ℝ) (551/160:ℚ) (551/391:ℚ) supportGridRelative551d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative551d160n64,support_relativeHlawka330Band2Box0602,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0602 valid_relativeHlawka330Band2Box0602
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(551/160 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0600 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0601 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0602 p ha hb X h he ht

#print axioms solution
