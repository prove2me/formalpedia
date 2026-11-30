-- Prove2me | solution 1 for Hlawka330.b1r85
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:40:31.077749+00:00
-- url     : https://prove2.me/submissions/4c80edce-d932-4210-8ce8-151382c3f7fe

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (543/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1132976381487/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1556598683317/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6132976381487/5000000000000 : ℝ) ^ (543/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6132976381487/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(543/160:ℚ)) ⟨6132976381487, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13822551446291/10000000000000 : ℝ) ^ (543/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13822551446291/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(543/160:ℚ)) ⟨13822551446291, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (543/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(280323029/227381250:ℚ),(3269356671/1515875000:ℚ),(720403/1000000:ℚ),(1132976381487/5000000000000:ℚ),(1556598683317/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0850_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_0_valid : cap_relativeHlawka330Band1Box0850_0.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_0) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0850_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202963/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_1_valid : cap_relativeHlawka330Band1Box0850_1.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_1) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0850_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(384827/20000000:ℚ),(5071/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_2_valid : cap_relativeHlawka330Band1Box0850_2.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_2) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0850_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(202963/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_3_valid : cap_relativeHlawka330Band1Box0850_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_3) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0850_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(622312387981/625000000000:ℚ),(1922973/100000000:ℚ),(1922973/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_4_valid : cap_relativeHlawka330Band1Box0850_4.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_4) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0850_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1063549/100000000:ℚ),(1063549/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_5_valid : cap_relativeHlawka330Band1Box0850_5.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_5) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0850_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(531453/50000000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0850_6_valid : cap_relativeHlawka330Band1Box0850_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0850_6) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0850 : ChartReplay 128 109 7 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 41993293980273720168471387290250953450272843250517602998274381169124895143582458996918078514989346038898977658921480737777369319987854799070899034326795158199415581561446663216528967191802549671975610021117849160610766427533997838785168778330194764184825450075679046265670606067275611123499732869913832409762507109038450236727407186805620353820344720779696649123203534244657273775290601095276925468965625428526289911674870230442879040260222023052750037632472530891219626765877226523109596643265959582937158974129896004369478569260637222249309894962968034532774713996020899445147102521834780473179714609214888618456652933952275236745529604650240554147459780934818099483165633016156588902862601683823819441252308663778408787241989701123940190549820951739720569050823814544982325258931667201927125823656425348296838200151660443505709849072525285303771332487373335095261832197392956667686795302711735565272081440178611807094428453352899688475321187856133687562058126207865260638678287079680462512533915904803126926333778288071206791608528396208986491538725570719040066091921561300782064884739325161659266753044262427577930375647691867727235988362914235534604948282498295018642108546673020609723829778196031393708321494292207023411922600547805577978026426934546851096575169621430647837085055282877049806615320697158900929164759794643666211827394702791389187453924113717146153728257776963574499472777809068983768014329691869540811178731835716159392035313385821527803745751506446370041125472777124171088346506509211282102804374990525296849622689451295639362858241477913921435314787503005273147537810865472035616073864355504602024293998470177560109184539561186249536672546229545800756811161186860508156582602409223600641265285741246261296339779128139816753993505226813613072742555050458320644041873612083090235516168626043484030187323018727411343806769446340475963721468159197651504774980514972132544853251730696856615976228916568602946583897094883892183539556851517983822216172708184223405205577161266137919166919988943881911818134328525442806672388385611406158893454908410363890805293278234232063352818651876002669043147087107599667019973153322826708427585647089703165629737826541154029278242137279621341956703941610078928254924312422179194621532763962566092727370413833553094173512200928094053468985258375513165974841377916318786813611888806500884145238647396534862523907960499531264554760856856648135167718295420649727807384717069859337109573150485490447153755458936534883111488819276919349173930976575816545344713143533624237076084185862482413235187268589057391498367628440771663338878672097374198459153083445196032597048687829791677106352727981477661921211460560707334715539327559082856772729987547233339525553861947980257336183550662474236621757167226355876366814154431828826903906528641605025165767187819298081177927289320 j.val
  caps := ![cap_relativeHlawka330Band1Box0850_0,cap_relativeHlawka330Band1Box0850_1,cap_relativeHlawka330Band1Box0850_2,cap_relativeHlawka330Band1Box0850_3,cap_relativeHlawka330Band1Box0850_4,cap_relativeHlawka330Band1Box0850_5,cap_relativeHlawka330Band1Box0850_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0850_0 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3817299641773500674994763188571280577381417073820872932453928481992070184436156723610721216637099617764916764660525545984507901087624692392329415712144025197901579680526848148985972152874606797441525597800292912058312007950497589803544285073166465 (-5331805770526287217257207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_1 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3817355199878130673663374122069525607815771630949838546874152432845101877462182573734824415515849724034693192911198455886000479118462845563774728065189371233555432727102224248527633638984319259824830921331184505703089058431992983652157831265226881 (-5331883370987229753090873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_2 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3817549171376105933618307337458741410780457646375883144772449742973402424358398055149136940622232630172991245185315730768707723813865371866119520415792399217240664100293577078710295104893553016044442719634621911712027319116579527414054225316663425 (-5332154441390520542642793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_3 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3817554354715450579047276460370686346670830966198915167417570460979136972869385799327383800292465015864377503915544978661091400260523882001909730774918311403243439678001438701762695113226571260410099195909030650393134631913111561286987185889394817 (-5332161541307832522357207/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_4 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3817280340997349311331876338546744564818633964356687187899445632545656886520699465804085678059908391972500597986126313870501279768340603008033470710945324355504642638254076204953957423360252460422583842037599691030096440235724233176457736480641155 (-533177888119872555711/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_5 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3817436752820276995343555380386192300686751014664899499106598101687782382929315371201874979664281081287089827162142424082966099174948495355988466616814584307048770625483094775546271618421612752578121961213786612179385413741366444815152543831580803 (-5331997407177933896010873/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_6 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3815996539843569181699581002984380808757472159383780931469100775968149342612470315766893461804343828111606631290133658992986298198383647389665515737937458743221035528204091954095568906628772787374619728465472624439348832671811670203097446591238404 (-166562053475667549806721/37896875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_7 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3816176524139394122422879243861632319089656804125854886515205184563660833582752498632445121843440996956752756283313442475917340212098436642688761895606385217673212206055892480010832497714512609613447501121990638266482950467942037092911563152822532 (-5330237133721926168479127/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_8 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3816359295456876207979890868644862717628683752890276728376972139915262761777132354444166889312246783626783037231173981529382826248567622690211657441014012809658890646501257405192311613947061720557630247032575796565957902912906949864062250393014532 (-5330492526534218417672793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_9 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3816549307821282281207647673188058819411688121798279028344069271002187499792894309693209551358394494918188443929889711734679566656016913430732197898038556840561564086724464693148964791425002702598228291536232253230032009141713793670000334697926916 (-533075786313008371887/121270000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_10 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3807985311206434406327313914881663678226909074230622575957748662223613265146712232134579483621624888569007417617761779829274401058510402753909516956597149531753149617638287346838104836708392162452016292786593201923674672151705787424427269850140933 (-5318796175707148955732793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_11 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3816929488831681640676123116333128236703712800086252029629165526651777921479052322704272795859111705693179555401325644763818421319394681915994116705583233647581101250513007210302134163370851874378735243233517222236904758266849996099685888500813953 (-2665644430457494533473199/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_12 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3815152671360770405499929295534099972980216153029780466807810955129889169837715184987543871028626814939210032484639419863809722182966522793670774333160686583097470932556650837597059431411899127515529949965818713108867028557717555781700571489828995 (-213152280821363083361421/48508000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_13 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3816259405475039821324875446242371440200001152476107059218052730035781521034011022958849734322959222352772226121354186845120475444500949155928104331427174594872243160745668806565920439803140253110180296771217107578317773359969604249654716808827140 (-1066070583535969664745279/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0850_14 : ReplayLeaf 109 7 := (decodeReplayLeaf 16 3807017224907891982156888608808522440835369076853591497348752923213009622262810121306633610727545197512895932549166045133200742924841716577977270924116866580571612105431966676160202073321685900938685605264367608712502554068160272934653406594994437 (-5317443925173030061292793/1212700000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0850 : ChartTree 109 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0850_0)
            (.leaf leaf_relativeHlawka330Band1Box0850_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0850_2)
            (.leaf leaf_relativeHlawka330Band1Box0850_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0850_4)
            (.leaf leaf_relativeHlawka330Band1Box0850_5))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0850_6)
              (.leaf leaf_relativeHlawka330Band1Box0850_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0850_8)
              (.leaf leaf_relativeHlawka330Band1Box0850_9)))))
      (.leaf leaf_relativeHlawka330Band1Box0850_10))
    (.split 2 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band1Box0850_11)
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0850_12)
          (.leaf leaf_relativeHlawka330Band1Box0850_13)))
      (.leaf leaf_relativeHlawka330Band1Box0850_14))

private def supportIndex_relativeHlawka330Band1Box0850 {n : ℕ} (start : ℕ) (h : start+n≤109)
    (j : Fin n) : Fin 109 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0850_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0850.support (supportIndex_relativeHlawka330Band1Box0850 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0850_through109 : ∀ j : Fin 45, ((model_relativeHlawka330Band1Box0850.support (supportIndex_relativeHlawka330Band1Box0850 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0850 : ∀ j, ((model_relativeHlawka330Band1Box0850.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0850 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0850_through64 a
    rwa [hEq] at hValid
  by_cases ht109 : j.val<109
  · let a : Fin 45 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0850 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0850_through109 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0850_0_valid : leaf_relativeHlawka330Band1Box0850_0.Valid model_relativeHlawka330Band1Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0850_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_1_valid : leaf_relativeHlawka330Band1Box0850_1.Valid model_relativeHlawka330Band1Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0850_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_2_valid : leaf_relativeHlawka330Band1Box0850_2.Valid model_relativeHlawka330Band1Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0850_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_3_valid : leaf_relativeHlawka330Band1Box0850_3.Valid model_relativeHlawka330Band1Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0850_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_4_valid : leaf_relativeHlawka330Band1Box0850_4.Valid model_relativeHlawka330Band1Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0850_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_5_valid : leaf_relativeHlawka330Band1Box0850_5.Valid model_relativeHlawka330Band1Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0850_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_6_valid : leaf_relativeHlawka330Band1Box0850_6.Valid model_relativeHlawka330Band1Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0850_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_7_valid : leaf_relativeHlawka330Band1Box0850_7.Valid model_relativeHlawka330Band1Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0850_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_8_valid : leaf_relativeHlawka330Band1Box0850_8.Valid model_relativeHlawka330Band1Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0850_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_9_valid : leaf_relativeHlawka330Band1Box0850_9.Valid model_relativeHlawka330Band1Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0850_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_10_valid : leaf_relativeHlawka330Band1Box0850_10.Valid model_relativeHlawka330Band1Box0850 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0850_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_11_valid : leaf_relativeHlawka330Band1Box0850_11.Valid model_relativeHlawka330Band1Box0850 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0850_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_12_valid : leaf_relativeHlawka330Band1Box0850_12.Valid model_relativeHlawka330Band1Box0850 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka330Band1Box0850_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_13_valid : leaf_relativeHlawka330Band1Box0850_13.Valid model_relativeHlawka330Band1Box0850 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0850_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0850_14_valid : leaf_relativeHlawka330Band1Box0850_14.Valid model_relativeHlawka330Band1Box0850 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0850) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0850_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0850 : tree_relativeHlawka330Band1Box0850.Valid model_relativeHlawka330Band1Box0850 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0850_0_valid,leaf_relativeHlawka330Band1Box0850_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0850_2_valid,leaf_relativeHlawka330Band1Box0850_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0850_4_valid,leaf_relativeHlawka330Band1Box0850_5_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0850_6_valid,leaf_relativeHlawka330Band1Box0850_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0850_8_valid,leaf_relativeHlawka330Band1Box0850_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0850_10_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0850_11_valid,⟨leaf_relativeHlawka330Band1Box0850_12_valid,leaf_relativeHlawka330Band1Box0850_13_valid⟩⟩,leaf_relativeHlawka330Band1Box0850_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0850 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0850.orders model_relativeHlawka330Band1Box0850.signs := by
    simpa only [model_relativeHlawka330Band1Box0850,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0850.orders model_relativeHlawka330Band1Box0850.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0850.orders model_relativeHlawka330Band1Box0850.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0850.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0850_0_valid
    · exact cap_relativeHlawka330Band1Box0850_1_valid
    · exact cap_relativeHlawka330Band1Box0850_2_valid
    · exact cap_relativeHlawka330Band1Box0850_3_valid
    · exact cap_relativeHlawka330Band1Box0850_4_valid
    · exact cap_relativeHlawka330Band1Box0850_5_valid
    · exact cap_relativeHlawka330Band1Box0850_6_valid
  have hExtra : model_relativeHlawka330Band1Box0850.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0850.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0850,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0850.signs i (model_relativeHlawka330Band1Box0850.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0850 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0850,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0850 valid_relativeHlawka330Band1Box0850
private def cap_relativeHlawka330Band1Box0851_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978485348561/10000000000000:ℚ),(5071/2500000:ℚ),(384827/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0851_3_valid : cap_relativeHlawka330Band1Box0851_3.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0851_3) (p:=(543/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(134573139/156250000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0851_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1995697070697/2000000000000:ℚ),(384827/20000000:ℚ),(531453/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0851_6_valid : cap_relativeHlawka330Band1Box0851_6.Valid (543/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0851_6) (p:=(543/160:ℚ)) (caps:=![⟨(134573139/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(134573139/156250000000:ℚ),(90522992927/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90522992927/10000000000000:ℚ),(90522992927/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0851 : ChartReplay 128 76 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative17d5n128 (by decide) (17/12:ℚ) 93045894154676299938335846033817118653498191608751871961694100422491863284972779741737576212623843368737813515985515572068492430650493468030298616615085947111623181210956513457321257841147039896993125098833231662678937120487074253649396514282439807473112554454044250160838492690462857014197289363470002401337595894074174083852661319088801614928714727939735418378933939454884016468696930153057238179599822183646970889718706420810046898191061870554562853892832952067780932832092160698204937888867248998890185126307402097264147588085846680449065255354740800175773174856016808076082321678713251488934245089867351062372708464989125613226956106903870058670594690925386006666681565470838640602537434685573995344186545256425835006984686377640970012521510165149270814190144224512205028146981992749107960782084490103307150357777743145538741835704189758407725721653898464936279290018411167786580302024141673613746895049305078792731721500289466735247885824035706118394443750527915153772208043776127514399781349036749604098554329929177936420814526030360930831115108837006926948974893928974652363709181347146236550865685060374098366709300187144865981609961351394846509918774570870668423408584213895402650318245983175690324593677759086020369849575685530919362940817579414544318613824059713229893556045848904922819174559718511252234573287881710757588837680282879237543625024008771771219522115552272730172744713103652075714566320731109634804099972919417437392841860475560187503977090631480664539874554937195682487090235255816757845047946675360310642493250979390594367965703320424399790039229807834100545714244109240788342151314133184781926791698189812617253101603072207406778447321933067302894507089865872011410128531876483956215718900977792429198512292416582201307919996122586421053389485590522746742139795159068628209167582451810778621215168932893658708899927360785503189335801584016593826837176505882902344567845877849224748361348943402005375103002903318560279482909897479890185424 j.val
  caps := ![cap_relativeHlawka330Band1Box0850_3,cap_relativeHlawka330Band1Box0850_1,cap_relativeHlawka330Band1Box0850_0,cap_relativeHlawka330Band1Box0851_3,cap_relativeHlawka330Band1Box0850_6,cap_relativeHlawka330Band1Box0850_5,cap_relativeHlawka330Band1Box0851_6,cap_relativeHlawka330Band1Box0850_2,cap_relativeHlawka330Band1Box0850_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0851_0 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3817179174715875458838672333892470910721715249479367764448252479363871315513525649594642791103470719459931868349346479922934236940131230064707010746937226311885934863490000590309847236689446559572500416367724679860678799419336309849048875711860992 (-2665818801632227743407793/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_1 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3814445471126914894195802783298474731181146362892187745723083972960458150650733133425283728492225756401149102331804328393932980395893262690597456544265811287818970183782027664200431934716693483408141087543280022703032993250043243383885981468070144 (-133195481740273178463/30317500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_2 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3806438097435624065173786503998033692415579722642259535056375697458290697048373988653731670725114494463115930293158038642986613463656188482727254355609124314308684187637057374341300180159384842537788831201868400494983396281699634285497052803825794 (-1063327002331902006855279/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_3 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816929723254064607620721282558237418895399688910363976570569000570542761887547409932237615756996584939901467610933529514966983394201729160546242554916556104061835778258918600221255607319510757909705602998139296234921339622398576415993301665321221 (-2665644562025769570477207/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_4 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816451657875544399585077599710648513834630269056380756879863110954987507830610886580882085562486148997642705878437272886607335826470897057131435350487340998854749295827068300113682857340400867332178103824368593029012281535119663214910067954684161 (-2665310749997981932047207/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_5 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3815475601216000652291704440815704313299660691953905859433246734490492740846129099216185456714503252150289696072552206263830406881960987213789492812011354602297857636592490968760527160901408653380029527772015962675951773137584772558204493362368769 (-5329258180785005694342793/1212700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_6 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816677041972762181781932692568128891898031595394758011785086112271435121249731816340511271377385845864346720413222077463100576189852688206984928557153913367911124752885701002507149273010954770283828325235827671878148279468816700312598964203233408 (-106618725273739874121/24254000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_7 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3817073189752096337729525366348753009690794817705876136127781544340301697700511575098291840139979810005795186989214809234936798549013768270544371949873824062794905268577562763776777846932592156605375908284707108178045154484135113675703251998347521 (-53314895280119031513/12127000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_8 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816548760835723432895581449380834505330515051968743488767266321834260870532387882874062234916059270579011688322821416467770631574978558245308460088543246426529067135240442674743438238598071774023582582973393843603374055989625038297647885285920896 (-1066151428231578432747189/242540000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_9 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816912219716178001578957541929035313599888218029511860449416453929919154544596423203684977050217540301834911106098560519779931559848511558902991922561178643044654160611441321251963119291804046582810840064536437900658456098543976211043987253846146 (-1332816173297400521922297/303175000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_10 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3817305710708512113773330825825612973784530349477380755507043456472092627065932981941154911424267622209843885850693159335282659723454945717855037488084034177633182905401641694837538657945857317622443060293685226133947039675513238887580457550221569 (-66647679438351517975149/15158750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_11 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816024123543898758917392864962873915886298687141219321711052313039260384140434818760152533940380104581541436615840590515161724336014306735002428080032775601210956718179964654949755547957404185127622449366345756796502440511265514606666825658589312 (-2665012104311518768212761/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_12 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816445328471219584834294737261477280936673227658043363828790457191625031790489173161344116758409727327074156627968187579191814931602000283857704707049722622378066738787770246568659621686027752509123714333347111209808816088942529470216423932694785 (-2665306309652752976700663/606350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_13 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3815819134193950126989862973543144789639687286688876600599185411439381395245494552225616762639795841334727403556282483510464019797058557223690856062220070192013290027277401494242453535266179561985969646840455312259591304744389138945974343887679616 (-266486894575447851338883/60635000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0851_14 : ReplayLeaf 76 9 := (decodeReplayLeaf 16 3816791752658552659854628971207983582044957628073321951973490706259305174271891323601929531967875455203659752927974687973934496797906929740081287350219464611146258210666290664104081554575393390806458613190537660354279751564468715106483815361380482 (-533109643120113739953/121270000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0851 : ChartTree 76 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band1Box0851_0)
          (.leaf leaf_relativeHlawka330Band1Box0851_1))
        (.leaf leaf_relativeHlawka330Band1Box0851_2))
      (.leaf leaf_relativeHlawka330Band1Box0851_3))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band1Box0851_4)
              (.leaf leaf_relativeHlawka330Band1Box0851_5))
            (.leaf leaf_relativeHlawka330Band1Box0851_6))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0851_7)
            (.leaf leaf_relativeHlawka330Band1Box0851_8)))
        (.leaf leaf_relativeHlawka330Band1Box0851_9))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0851_10)
            (.leaf leaf_relativeHlawka330Band1Box0851_11))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0851_12)
            (.leaf leaf_relativeHlawka330Band1Box0851_13)))
        (.leaf leaf_relativeHlawka330Band1Box0851_14)))

private def supportIndex_relativeHlawka330Band1Box0851 {n : ℕ} (start : ℕ) (h : start+n≤76)
    (j : Fin n) : Fin 76 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0851_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0851.support (supportIndex_relativeHlawka330Band1Box0851 0 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0851_through76 : ∀ j : Fin 12, ((model_relativeHlawka330Band1Box0851.support (supportIndex_relativeHlawka330Band1Box0851 64 (by decide) j)).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0851 : ∀ j, ((model_relativeHlawka330Band1Box0851.support j).witness).Valid supportGridRelative17d5n128 (17/12:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0851 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0851_through64 a
    rwa [hEq] at hValid
  by_cases ht76 : j.val<76
  · let a : Fin 12 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0851 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0851_through76 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0851_0_valid : leaf_relativeHlawka330Band1Box0851_0.Valid model_relativeHlawka330Band1Box0851 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka330Band1Box0851_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_1_valid : leaf_relativeHlawka330Band1Box0851_1.Valid model_relativeHlawka330Band1Box0851 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0851_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_2_valid : leaf_relativeHlawka330Band1Box0851_2.Valid model_relativeHlawka330Band1Box0851 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0851_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_3_valid : leaf_relativeHlawka330Band1Box0851_3.Valid model_relativeHlawka330Band1Box0851 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band1Box0851_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_4_valid : leaf_relativeHlawka330Band1Box0851_4.Valid model_relativeHlawka330Band1Box0851 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0851_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_5_valid : leaf_relativeHlawka330Band1Box0851_5.Valid model_relativeHlawka330Band1Box0851 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0851_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_6_valid : leaf_relativeHlawka330Band1Box0851_6.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0851_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_7_valid : leaf_relativeHlawka330Band1Box0851_7.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0851_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_8_valid : leaf_relativeHlawka330Band1Box0851_8.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0851_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_9_valid : leaf_relativeHlawka330Band1Box0851_9.Valid model_relativeHlawka330Band1Box0851 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0851_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_10_valid : leaf_relativeHlawka330Band1Box0851_10.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band1Box0851_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_11_valid : leaf_relativeHlawka330Band1Box0851_11.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band1Box0851_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_12_valid : leaf_relativeHlawka330Band1Box0851_12.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0851_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_13_valid : leaf_relativeHlawka330Band1Box0851_13.Valid model_relativeHlawka330Band1Box0851 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0851_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0851_14_valid : leaf_relativeHlawka330Band1Box0851_14.Valid model_relativeHlawka330Band1Box0851 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0851) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0851_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0851 : tree_relativeHlawka330Band1Box0851.Valid model_relativeHlawka330Band1Box0851 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0851_0_valid,leaf_relativeHlawka330Band1Box0851_1_valid⟩,leaf_relativeHlawka330Band1Box0851_2_valid⟩,leaf_relativeHlawka330Band1Box0851_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0851_4_valid,leaf_relativeHlawka330Band1Box0851_5_valid⟩,leaf_relativeHlawka330Band1Box0851_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0851_7_valid,leaf_relativeHlawka330Band1Box0851_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0851_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0851_10_valid,leaf_relativeHlawka330Band1Box0851_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0851_12_valid,leaf_relativeHlawka330Band1Box0851_13_valid⟩⟩,leaf_relativeHlawka330Band1Box0851_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0851 (p : ℝ) (hpa : (543/160 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0851.orders model_relativeHlawka330Band1Box0851.signs := by
    simpa only [model_relativeHlawka330Band1Box0851,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0851.orders model_relativeHlawka330Band1Box0851.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0851.orders model_relativeHlawka330Band1Box0851.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0851.caps j).Valid (543/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0850_3_valid
    · exact cap_relativeHlawka330Band1Box0850_1_valid
    · exact cap_relativeHlawka330Band1Box0850_0_valid
    · exact cap_relativeHlawka330Band1Box0851_3_valid
    · exact cap_relativeHlawka330Band1Box0850_6_valid
    · exact cap_relativeHlawka330Band1Box0850_5_valid
    · exact cap_relativeHlawka330Band1Box0851_6_valid
    · exact cap_relativeHlawka330Band1Box0850_2_valid
    · exact cap_relativeHlawka330Band1Box0850_4_valid
  have hExtra : model_relativeHlawka330Band1Box0851.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0851.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0851,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0851.signs i (model_relativeHlawka330Band1Box0851.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0851 p (543/160 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridRelative17d5n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative17d5n128,support_relativeHlawka330Band1Box0851,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0851 valid_relativeHlawka330Band1Box0851
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (543/160 : ℝ)≤p) (hb : p≤(17/5 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (280323029/227381250 : ℝ) (3269356671/1515875000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0850 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0851 p ha hb X h he ht

#print axioms solution
