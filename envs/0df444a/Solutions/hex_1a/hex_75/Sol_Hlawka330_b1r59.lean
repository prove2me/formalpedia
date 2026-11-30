-- Prove2me | solution 1 for Hlawka330.b1r59
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:54:00.612787+00:00
-- url     : https://prove2.me/submissions/0b0e881b-1468-4171-b406-094b28d2c31d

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

def gridExponentsRelative17d5n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridRelative17d5n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative17d5n128[i.val]!⟩

theorem supportGridValidRelative17d5n128 : supportGridRelative17d5n128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0590_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(212203/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_0_valid : cap_relativeHlawka330Band1Box0590_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(212203/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_1_valid : cap_relativeHlawka330Band1Box0590_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_1) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(212203/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_2_valid : cap_relativeHlawka330Band1Box0590_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_2) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(247859/12500000:ℚ),(212069/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_3_valid : cap_relativeHlawka330Band1Box0590_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_3) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(1096849/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_4_valid : cap_relativeHlawka330Band1Box0590_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977866633087/10000000000000:ℚ),(212069/100000000:ℚ),(247859/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_5_valid : cap_relativeHlawka330Band1Box0590_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_5) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977866636381/10000000000000:ℚ),(247859/12500000:ℚ),(1096849/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_6_valid : cap_relativeHlawka330Band1Box0590_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_6) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0590_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9955762673881/10000000000000:ℚ),(1981629/100000000:ℚ),(1981629/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0590_7_valid : cap_relativeHlawka330Band1Box0590_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0590_7) (p:=(27/8:ℚ)) (caps:=![⟨(895511761/1000000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(895511761/1000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(895511761/1000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0590 : ChartReplay 128 70 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 450721711427912017992743892564354425757044817881143956588524319140191216961054885425769620131813190232526889130250652282538538602226949170499603986193824791231534810998943795203738470809954983862158296716398211535073310385689177368669993691172386312643707697533497622817085936037477178072744165375608670952114688443464723990165712561241920102465055977021369033273748875648710961434306221689875540192643421817335230910283015890357326536388543909099055251686382736276593562416554039717765205987194248223056787350561874526922055858020679076391836199210622193179703318543507776606008745434077044088495509313815301592819733698294083391872431204206954056936629130265377661993707409702001662935610704821885605754613729628607812705782752264930867724693468774504304762032495430447798026150336927464085841542799564660921223215048817445093286080318795891650132560079556355732340329133805388007856554818719011768326230167168398858997320415411270545291770390268398265494299391632561549586147774207674782115681678964850956920133860859874905801102397419697436113878775936786702050867490401550132427046840856679058584639924412810161682047357899145756899096705926408542801616765921255443272863403836317798306125124257897620173367557723814284057134458910283865074084819276253548611152753780426232218264290609351947459049186019296911576418407623356511201241372657675591766352550057370055805530676752741076431169315875978177515155232071711888786714152593547240854934064059861212484490754232502703947258349891391133800877473333090577694133627885065147053779035607745740522732667909848815234125196966892294090741941291154945519817077821385792926193414151694404050099863244280698890152489607103994481569672756897339311752858068703999371521475016649015863010099847878417149265567180011277996826372208358061467800305851664190312770422108 j.val
  caps := ![cap_relativeHlawka330Band1Box0590_0,cap_relativeHlawka330Band1Box0590_1,cap_relativeHlawka330Band1Box0590_2,cap_relativeHlawka330Band1Box0590_3,cap_relativeHlawka330Band1Box0590_4,cap_relativeHlawka330Band1Box0590_5,cap_relativeHlawka330Band1Box0590_6,cap_relativeHlawka330Band1Box0590_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0590_0 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3783376899754166054788237300206731107816541936670018794439617035728995939042591119539845693607653867837015001075000809776610381542272887179576023457683436686317037065280454516902783311052401322334200890389944600673600681388763384290446782352420993 (-87587145387878389862411/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_1 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3782198744954056324406126766857932442543968418590681606131397223798526497689884047016217046152996710550963382668079903764263769776058744253270251371791401315369139969768068499977652713896512489156261636700227020192141421158170567212568179944550529 (-437799356591845565536741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_2 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3770987442421629960157581997562032485684972809094724033855948561996457578943405911125115267568227517518544039965933791116037379842768480165757498031949103159382931881804060073615722120811898819037743857591539434501538277481931980042194680005136513 (-54562702617344455837901/12562500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_3 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3781940984521135187701104419594375907205609521971490225569823125103326884063360782446594135521933148696263374912610970743233041928629461874062450188108775370488822032326613761786009674622076649761691930879827675352111128749585463062062192001085571 (-4377695183892803989/1005000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_4 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3781940724051821403059546349357864435408637392054877530872423943105594147161184465784575074960188042004138779201926933434651163349910936894156810771613157525798956461370514356167056284047881474918611963625335610010319533275923421830106199707897985 (-437769486171110698973227/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_5 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3770391202115446624404523708568652166590327972144343439799156110343070896063791553141601294926418372835530826829471982185137682572066618834370570336062025991254205823872400092699763860209517094633338463856424682938542259839115957227582340120580225 (-436432597567680486133189/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_6 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3782940613653577278806822092276025069997141088704760485586594070457831096291444877293221383826813816112954622700553844315581846721895096866087625128768766429786065511835997810827944495211470303729904731439328409510316822834275933772150024685293696 (-437885228155478190586741/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_7 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3782130814557021281085515980735666834706860474328787230291469640231679683874603253820501034369662644955883881201075678048254086673309011124264482485221538572850038524656281765526289644228861731954863846225321329769428997355880180221332236925350151 (-218895745462653009091541/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_8 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3781453724575839315953449951904803457642156498560670271960674291975540227371143187642934445779471368196255762597128529740819600227932044522152730774725195186846368827916244682745177690460368425328088591737463457028118991659038929143120707355881735 (-437713118170574707423369/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_9 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3775609913192567305864129572479426946011473372853997058917861546098651524126572305450752831750871359310973212515333298677924181196748561820196803843704358020980847626950429225646017631431359760390013421815571213005462223899612224844692035382751495 (-218518338600615286831757/50250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_10 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3778523366654970463347817226252443240466925813292990879992638590598546637334570850794175906296853036298126012623544871290255609613143174864818757921076827164007417870240061970010389663103654110078694415668661330713174616907029671214440492154958086 (-437373918944683338583189/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_11 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3781955362427256523463965316049292283132095192961681614026850458639573833245708520501494068997761332460041516969426560041576539420056810506176266980855437041768325513757818813318191761689661390914921845533290287528544248176483044824479918781227139 (-87554236430027825078699/20100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_12 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3783216815313914339443285078356250255484350225197561448035072442332635225480121692129749519339297053725254957362514161922370500623913521738127271809947527427296726584403049705726190713074598337801349959982331164113858890928248301595000849558876423 (-437917196526119695963063/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_13 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3776060785574727600591481340721408330237355728990253510906343726134617520090289706295391993949806813113124022925074064336751176855787676399661336489876698097963522739587757467621405514620657940016546650765059627849612862840130374533349841460211975 (-437088867482725293887749/100500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0590_14 : ReplayLeaf 70 8 := (decodeReplayLeaf 16 3779000572484755520350463160740814137027503699530552269267057930263601570491598958035214327626819543521044255545280568532781317713439318983973911878328811233519478114667843354513983474021624375097588699023717506005768207622240760509622456306577670 (-218714578873803304079981/50250000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0590 : ChartTree 70 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0590_0)
          (.leaf leaf_relativeHlawka330Band1Box0590_1))
        (.leaf leaf_relativeHlawka330Band1Box0590_2))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0590_3)
          (.leaf leaf_relativeHlawka330Band1Box0590_4))
        (.leaf leaf_relativeHlawka330Band1Box0590_5)))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0590_6)
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band1Box0590_7)
              (.leaf leaf_relativeHlawka330Band1Box0590_8))
            (.leaf leaf_relativeHlawka330Band1Box0590_9)))
        (.leaf leaf_relativeHlawka330Band1Box0590_10))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0590_11)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0590_12)
            (.leaf leaf_relativeHlawka330Band1Box0590_13)))
        (.leaf leaf_relativeHlawka330Band1Box0590_14)))

private def supportIndex_relativeHlawka330Band1Box0590 {n : ℕ} (start : ℕ) (h : start+n≤70)
    (j : Fin n) : Fin 70 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0590_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0590.support (supportIndex_relativeHlawka330Band1Box0590 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0590_through70 : ∀ j : Fin 6, ((model_relativeHlawka330Band1Box0590.support (supportIndex_relativeHlawka330Band1Box0590 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0590 : ∀ j, ((model_relativeHlawka330Band1Box0590.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0590 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0590_through64 a
    rwa [hEq] at hValid
  by_cases ht70 : j.val<70
  · let a : Fin 6 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0590 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0590_through70 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0590_0_valid : leaf_relativeHlawka330Band1Box0590_0.Valid model_relativeHlawka330Band1Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0590_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_1_valid : leaf_relativeHlawka330Band1Box0590_1.Valid model_relativeHlawka330Band1Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0590_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_2_valid : leaf_relativeHlawka330Band1Box0590_2.Valid model_relativeHlawka330Band1Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0590_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_3_valid : leaf_relativeHlawka330Band1Box0590_3.Valid model_relativeHlawka330Band1Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0590_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_4_valid : leaf_relativeHlawka330Band1Box0590_4.Valid model_relativeHlawka330Band1Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0590_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_5_valid : leaf_relativeHlawka330Band1Box0590_5.Valid model_relativeHlawka330Band1Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0590_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_6_valid : leaf_relativeHlawka330Band1Box0590_6.Valid model_relativeHlawka330Band1Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band1Box0590_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_7_valid : leaf_relativeHlawka330Band1Box0590_7.Valid model_relativeHlawka330Band1Box0590 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0590_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_8_valid : leaf_relativeHlawka330Band1Box0590_8.Valid model_relativeHlawka330Band1Box0590 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0590_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_9_valid : leaf_relativeHlawka330Band1Box0590_9.Valid model_relativeHlawka330Band1Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0590_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_10_valid : leaf_relativeHlawka330Band1Box0590_10.Valid model_relativeHlawka330Band1Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0590_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_11_valid : leaf_relativeHlawka330Band1Box0590_11.Valid model_relativeHlawka330Band1Box0590 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0590_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_12_valid : leaf_relativeHlawka330Band1Box0590_12.Valid model_relativeHlawka330Band1Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0590_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_13_valid : leaf_relativeHlawka330Band1Box0590_13.Valid model_relativeHlawka330Band1Box0590 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band1Box0590_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0590_14_valid : leaf_relativeHlawka330Band1Box0590_14.Valid model_relativeHlawka330Band1Box0590 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0590) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0590_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0590 : tree_relativeHlawka330Band1Box0590.Valid model_relativeHlawka330Band1Box0590 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0590_0_valid,leaf_relativeHlawka330Band1Box0590_1_valid⟩,leaf_relativeHlawka330Band1Box0590_2_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0590_3_valid,leaf_relativeHlawka330Band1Box0590_4_valid⟩,leaf_relativeHlawka330Band1Box0590_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0590_6_valid,⟨⟨leaf_relativeHlawka330Band1Box0590_7_valid,leaf_relativeHlawka330Band1Box0590_8_valid⟩,leaf_relativeHlawka330Band1Box0590_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0590_10_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0590_11_valid,⟨leaf_relativeHlawka330Band1Box0590_12_valid,leaf_relativeHlawka330Band1Box0590_13_valid⟩⟩,leaf_relativeHlawka330Band1Box0590_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0590 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0590.orders model_relativeHlawka330Band1Box0590.signs := by
    simpa only [model_relativeHlawka330Band1Box0590,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0590.orders model_relativeHlawka330Band1Box0590.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0590.orders model_relativeHlawka330Band1Box0590.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0590.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0590_0_valid
    · exact cap_relativeHlawka330Band1Box0590_1_valid
    · exact cap_relativeHlawka330Band1Box0590_2_valid
    · exact cap_relativeHlawka330Band1Box0590_3_valid
    · exact cap_relativeHlawka330Band1Box0590_4_valid
    · exact cap_relativeHlawka330Band1Box0590_5_valid
    · exact cap_relativeHlawka330Band1Box0590_6_valid
    · exact cap_relativeHlawka330Band1Box0590_7_valid
  have hExtra : model_relativeHlawka330Band1Box0590.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0590.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0590,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0590.signs i (model_relativeHlawka330Band1Box0590.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0590 p (27/8 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0590,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0590 valid_relativeHlawka330Band1Box0590
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0590 p ha hb X h he ht

#print axioms solution
