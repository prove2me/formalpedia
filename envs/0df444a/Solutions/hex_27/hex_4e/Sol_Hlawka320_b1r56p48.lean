-- Prove2me | solution 1 for Hlawka320.b1r56p48
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T17:41:20.386865+00:00
-- url     : https://prove2.me/submissions/e1948227-b404-4d70-9f0e-8ffa386e0e27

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

def gridExponentsRelative263d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10225320702592, 10225320702595), (10452161957323, 10452161957326), (10680510753026, 10680510753029),
  (10910354383062, 10910354383065), (11141680433807, 11141680433810), (11374476773726, 11374476773729), (11608731543014, 11608731543017),
  (11844433143758, 11844433143761), (12081570230582, 12081570230585), (12320131701754, 12320131701757), (12560106690722, 12560106690725),
  (12801484558055, 12801484558058), (13044254883758, 13044254883761), (13288407459948, 13288407459951), (13533932283864, 13533932283867),
  (13780819551194, 13780819551197), (14029059649698, 14029059649701), (14278643153115, 14278643153118), (14529560815335, 14529560815338),
  (14781803564819, 14781803564822), (15035362499259, 15035362499262), (15290228880461, 15290228880464), (15546394129446, 15546394129449),
  (15803849821742, 15803849821745), (16062587682873, 16062587682876), (16322599584034, 16322599584037), (16583877537926, 16583877537929),
  (16846413694764, 16846413694767), (17110200338438, 17110200338441), (17375229882816, 17375229882819), (17641494868198, 17641494868201),
  (17908987957891, 17908987957894), (18177701934919, 18177701934922), (18447629698855, 18447629698858), (18718764262764, 18718764262767),
  (18991098750260, 18991098750263), (19264626392662, 19264626392665), (19539340526261, 19539340526264), (19815234589673, 19815234589676),
  (20092302121286, 20092302121289), (20370536756800, 20370536756803), (20649932226844, 20649932226847), (20930482354677, 20930482354680),
  (21212181053964, 21212181053967), (21495022326626, 21495022326629), (21779000260762, 21779000260765), (22064109028636, 22064109028639),
  (22350342884729, 22350342884732), (22637696163856, 22637696163859), (22926163279337, 22926163279340), (23215738721234, 23215738721237),
  (23506417054631, 23506417054634), (23798192917979, 23798192917982), (24091061021483, 24091061021486), (24385016145539, 24385016145542),
  (24680053139223, 24680053139226), (24976166918820, 24976166918823), (25273352466397, 25273352466400), (25571604828420, 25571604828423),
  (25870919114407, 25870919114410), (26171290495627, 26171290495630), (26472714203828, 26472714203831), (26775185530006, 26775185530009),
  (27078699823207, 27078699823210)
]

def supportGridRelative263d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative263d80n64[i.val]!⟩

theorem supportGridValidRelative263d80n64 : supportGridRelative263d80n64.Valid (263/183:ℚ) (263/183:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (131/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2357128302609/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1628625513187/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12357128302609/10000000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12357128302609/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(131/40:ℚ)) ⟨12357128302609, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3496438453949/2500000000000 : ℝ) ^ (131/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3496438453949/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(131/40:ℚ)) ⟨3496438453949, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (131/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(202642597/170300000:ℚ),(191270949/85150000:ℚ),(71317/100000:ℚ),(2357128302609/10000000000000:ℚ),(1628625513187/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560480_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_0_valid : cap_relativeHlawka320Band1BoxCap560480_0.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_0) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(2328131/100000000:ℚ),(53801/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_1_valid : cap_relativeHlawka320Band1BoxCap560480_1.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_1) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(269211/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_2_valid : cap_relativeHlawka320Band1BoxCap560480_2.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_2) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131750339/5000000000000:ℚ),(53801/20000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_3_valid : cap_relativeHlawka320Band1BoxCap560480_3.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_3) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4974284350339/5000000000000:ℚ),(58159/2500000:ℚ),(58159/2500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_4_valid : cap_relativeHlawka320Band1BoxCap560480_4.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_4) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(269211/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_5_valid : cap_relativeHlawka320Band1BoxCap560480_5.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_5) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(2328131/100000000:ℚ),(648841/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_6_valid : cap_relativeHlawka320Band1BoxCap560480_6.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_6) (p:=(131/40:ℚ)) (caps:=![⟨(1378130377/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1378130377/1250000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4987131754433/5000000000000:ℚ),(648841/50000000:ℚ),(2328131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_7_valid : cap_relativeHlawka320Band1BoxCap560480_7.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_7) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1378130377/1250000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560480_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1298671/100000000:ℚ),(1298671/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560480_8_valid : cap_relativeHlawka320Band1BoxCap560480_8.Valid (131/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560480_8) (p:=(131/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/10000000000000:ℚ),(106721895059/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560480 : ChartReplay 64 111 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 115193634368694290285691295707457986446154983229420912833237204663787271920035839067779324225933562844675049523557165509482362349246346219487594356348354999318052230365667301229858916303501849955117021692387167250735667676109074036363644335725031920161331718048560881593730553152671297831886308709230340003766165173527152541513965073699001918866735725719547850542258931632047459660132170188269181755105113050597701524441661954309175209809445932298992656469144368430439816870180741124138325466283257001099880954616744460240040293568769142807873962944569761946829873394375518216262047073910953038712940122786761582128075546659858091841178490916213270422512101414943897725700397144288418305941958244325574366169892267262233696938616091627056646086536511044728376891963135413259846171600415724452470084609643891725042752099760665686824142330648587850359331644653029780210791524286706690847282825634341565951303670696986072991748995302577084002008967921754721631820248229379327882664518856652312766324809537680112969675787754826751639998161006553384456703929283598314865420081670841387504201652669777604344966010618936859885925916181318255836530271305624489905682229681511213692721720821335990655787976298800984961393453413447633813424115763168425979939951059577133412226968296701021465354725706364749730312807253736950695445647548361172928534552768376337754018266725075376353406080871562426178483604957419100002984048177015250435379494433033935195760831968847233121022911920992608122576961835854396933451452770949233943759194330931802526719304008963297677372958341419873979035306917384372686066260111640512891042165094608262819269644351675349347797596707843823767526573657361877769799696458619765802212488598083992228989620963469493293556219399863367686891138174311868411641769865794009625263596834857928624950097397131902906762892222367237920074640753763702134647657527508922412273451935325082416285464030930453111036049156350890955335054814852785025971568514176855092304016176716083551740725859326119775212347338528548412173976539686175935749361594457621450895775418842909897902892587041761905942943305122948607302265208567636505635636499297210440507201186541488298282782813812439947841339777570699926864497540464082006196352666474331555196960666073891846336675728100162868350868453182480553587046074571885659897807375205680692507530889163869690427853096719289341799048191935638589294269946924166209134294642150822463186432200945856040311551887983521850853578225190684826532437165470851783651181543223869014730641052299912836640666985709317797761183291257965915524384804093082119765166404884171883435620923201206839707854120654918333099937364822847331459171106674407763506521671489609087468491793334757472454979357076954058395218204159805000680822685838374537976792925306662798849395491317964541543269312723279657511656031219501466139095736945493860170677688589722035063800849 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560480_0,cap_relativeHlawka320Band1BoxCap560480_1,cap_relativeHlawka320Band1BoxCap560480_2,cap_relativeHlawka320Band1BoxCap560480_3,cap_relativeHlawka320Band1BoxCap560480_4,cap_relativeHlawka320Band1BoxCap560480_5,cap_relativeHlawka320Band1BoxCap560480_6,cap_relativeHlawka320Band1BoxCap560480_7,cap_relativeHlawka320Band1BoxCap560480_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560480_0 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593627869824704291164540219604775196265417063949183997461403263757297025119301324527490137055531184403249423921315170938001909194988927201315578292455466456638866457193241042527412725783198551021729831261636972184774687798098268905744981623009536 (-3524377971632648606979561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_1 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593572363813937415620277233237707805092797633837872424023903880866137934811246158015219410930933261852192556844451731516911795394251359173456604021423876132280492051769698252656999452958298253541675743096959631383192660569304428541410891216417024 (-88108084667292369472929/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_2 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3592818852136089871617899899640503443103953372821015817013842689030899148875402650764118831019974073875238406931007174721623879171465679711414373805746164754201064624016951972772922559591668166005211102351488629817615663989450528436212451210309760 (-3523584400483961918473973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_3 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3592818435385188598234119320631585489511544155690099422410883229122773747253220251847366048474967511357245099616360446277135934294433857014436118301369696349186133141047796468596059536239215191709567418464592818751971560410082822302503132528779392 (-3523584019848259234854759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_4 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593718226629656702206952532857940094738484638683228993562732097131731815849945342361714685599234125741636297199437471981891877566575941564800655603399788869327919675078265801813380589826118261846648270635315204930145398681352503158358593491398914 (-88111661194418035155429/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_5 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593607318795846893288296371216987028321424680818587585048472221141153887869989871340671948075615056820654990976738667790642239064001102865197738232039668693290245498174061220057817387639763879779414593646554001960446074608610537243263056147607808 (-88108943940108644089179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_6 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3592975055583567139533544623911839563335237097078296252741797533500809786233222884564868471751576481188422005807209691304387131557046832731708300647127830088080195872527940951519744471598106139260251765959720691696178062609976102737840194596012160 (-3523737611820295253623973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_7 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3591707325386447187506659621920060786498076183605386302016846104308912746103223752292121011678612443175073290434108600741222312790518837076105013563294508920110111948719799449633920490135321202450246786784406132902081104642805144368459437583331586 (-880623572698888005190393/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_8 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593835802477898168960321657589740230680120947725456141663319770083425308298768208193407821432903346478967324496766314731097731291764512924077259376798696602454923105533080800141255954439794294080733956535327683094098761235364883560715426326081792 (-3524581785277213556173973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_9 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593350782568700323025930380336846747071828238038751437861480780539871670780314428382155213262334551410315335327044381683623857187142121763723866852638488893282411694654203473240972035222395466791674561297919826962582718227811744617627841688572032 (-3524106092273015194854759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_10 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593164260493099862410646539236724803940756965492307014622523027806942393697343466836011655521935382421880460264284576695674007948503412269482041431020666227220561440139960847489538815059261092706882135780255418015404527307436104230905386021646594 (-3523923158251022948004759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_11 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3592312004898397415065607214818520212839114734247684839348166110820269279674862723292667076324444609535678195162390232709419312624631268453888120659086580954977106873765712275912313757730002555038854287548810075432978716818134423820334525319966976 (-88077182802565309279179/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_12 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3592106442515958725996826275437305004112229990785628485090360141976726264336523888967448370124982386139232555337567129395165687048702772560112624158247577297985893517633280582574796341065134201776113282151088295155915956634327284917804895465861376 (-1761442867028427608443187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_13 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593730703109786885652710061023818271441558545316385960558908243468344319795903311593346049914009846938858613025976574350436471031535207307252380847449410010347978660308823661950642111888895402035378889374558153748653501669295934681585592491012353 (-3524478679284021074089129/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_14 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593873596575328302653792194120574546903491973401053260788451014939739419293823727241733971893691020169295823991961424915970053780198485519840881880018906124765448719324127478929956544624858707778210973414171980045280106441212702957357580570816770 (-704923759784460376393983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_15 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593515529409669265147414241612045341399169397451932092944155780133685866730722531138907599766784809114068506817514571064950411023409175584462945038585736436673180350409855457808225063948642131584447738039212271568628982730272176766978276645892352 (-3524267665228257329673973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_16 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593145454608644243500758504580853639767418659049685865999872543356829772745883847061544056129424432345171821862637700258286598065273258157504452235088577632011531793701408910329445290538889227093669063241398052121602679776963027663273218995351809 (-440488087012779106865841/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560480_17 : ReplayLeaf 111 9 := (decodeReplayLeaf 16 3593452600023459054878744681130184248841153891393764154214997946560477898851079815038080988227567998953867138206685200082904455907008607706633815513044191898716298621301474099541701371801720149113654978098920667734359259521793697655551806042849410 (-3524205968674630879093187/851500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560480 : ChartTree 111 9 :=
  .split 0 true
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_1))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_3)))
          (.leaf leaf_relativeHlawka320Band1BoxCap560480_4))
        (.split 2 false
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560480_7))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560480_9))
            (.leaf leaf_relativeHlawka320Band1BoxCap560480_10))))
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560480_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560480_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560480_13))
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band1BoxCap560480_14)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560480_15)
            (.leaf leaf_relativeHlawka320Band1BoxCap560480_16)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560480_17)

private def supportIndex_relativeHlawka320Band1BoxCap560480 {n : ℕ} (start : ℕ) (h : start+n≤111)
    (j : Fin n) : Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560480_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560480.support (supportIndex_relativeHlawka320Band1BoxCap560480 0 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560480_through111 : ∀ j : Fin 47, ((model_relativeHlawka320Band1BoxCap560480.support (supportIndex_relativeHlawka320Band1BoxCap560480 64 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560480 : ∀ j, ((model_relativeHlawka320Band1BoxCap560480.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560480 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560480_through64 a
    rwa [hEq] at hValid
  by_cases ht111 : j.val<111
  · let a : Fin 47 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560480 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560480_through111 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560480_0_valid : leaf_relativeHlawka320Band1BoxCap560480_0.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560480_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_1_valid : leaf_relativeHlawka320Band1BoxCap560480_1.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560480_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_2_valid : leaf_relativeHlawka320Band1BoxCap560480_2.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560480_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_3_valid : leaf_relativeHlawka320Band1BoxCap560480_3.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560480_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_4_valid : leaf_relativeHlawka320Band1BoxCap560480_4.Valid model_relativeHlawka320Band1BoxCap560480 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560480_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_5_valid : leaf_relativeHlawka320Band1BoxCap560480_5.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560480_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_6_valid : leaf_relativeHlawka320Band1BoxCap560480_6.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560480_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_7_valid : leaf_relativeHlawka320Band1BoxCap560480_7.Valid model_relativeHlawka320Band1BoxCap560480 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560480_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_8_valid : leaf_relativeHlawka320Band1BoxCap560480_8.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560480_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_9_valid : leaf_relativeHlawka320Band1BoxCap560480_9.Valid model_relativeHlawka320Band1BoxCap560480 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560480_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_10_valid : leaf_relativeHlawka320Band1BoxCap560480_10.Valid model_relativeHlawka320Band1BoxCap560480 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 true true).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560480_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_11_valid : leaf_relativeHlawka320Band1BoxCap560480_11.Valid model_relativeHlawka320Band1BoxCap560480 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560480_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_12_valid : leaf_relativeHlawka320Band1BoxCap560480_12.Valid model_relativeHlawka320Band1BoxCap560480 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560480_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_13_valid : leaf_relativeHlawka320Band1BoxCap560480_13.Valid model_relativeHlawka320Band1BoxCap560480 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560480_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_14_valid : leaf_relativeHlawka320Band1BoxCap560480_14.Valid model_relativeHlawka320Band1BoxCap560480 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560480_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_15_valid : leaf_relativeHlawka320Band1BoxCap560480_15.Valid model_relativeHlawka320Band1BoxCap560480 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560480_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_16_valid : leaf_relativeHlawka320Band1BoxCap560480_16.Valid model_relativeHlawka320Band1BoxCap560480 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560480_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560480_17_valid : leaf_relativeHlawka320Band1BoxCap560480_17.Valid model_relativeHlawka320Band1BoxCap560480 ((tailRatioRanges (1/4:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560480) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560480_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560480 : tree_relativeHlawka320Band1BoxCap560480.Valid model_relativeHlawka320Band1BoxCap560480 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560480_0_valid,leaf_relativeHlawka320Band1BoxCap560480_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560480_2_valid,leaf_relativeHlawka320Band1BoxCap560480_3_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560480_4_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560480_5_valid,leaf_relativeHlawka320Band1BoxCap560480_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560480_7_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560480_8_valid,leaf_relativeHlawka320Band1BoxCap560480_9_valid⟩,leaf_relativeHlawka320Band1BoxCap560480_10_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560480_11_valid,leaf_relativeHlawka320Band1BoxCap560480_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560480_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560480_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560480_15_valid,leaf_relativeHlawka320Band1BoxCap560480_16_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560480_17_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560480 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560480.orders model_relativeHlawka320Band1BoxCap560480.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560480,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560480.orders model_relativeHlawka320Band1BoxCap560480.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560480.orders model_relativeHlawka320Band1BoxCap560480.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560480.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560480_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560480.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560480.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560480,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560480.signs i (model_relativeHlawka320Band1BoxCap560480.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560480 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560480,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560480 valid_relativeHlawka320Band1BoxCap560480
private def model_relativeHlawka320Band1BoxCap560481 : ChartReplay 64 124 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative263d80n64 (by decide) (263/183:ℚ) 403414650738731668897833445784101830613859030378403641788161793669167958130009701062286750335153215976024590005011602150991737278707103273644099273071384749280166634660894688816375370835063974070632354708931170333185912275796357605576392278455780383165579578292420125718219177015330658426865035608144568683716219267735101449180199977123563021978558951920070453060331937267257629290785562880693933474183290641905330401787261737865587246588265160587401408672298004755706397082251062784318385846888923235935234830604342146381055046256118849458923430466462338456405945874092100558223140604782501679047600221532055446457624851643361058122955281501653989335269041547328780498673870615316874707426201744188664828076563493083563296722460490651102062565676821074446499633031733045301714802824449399625142745043457232885478912338758861756155810363905959680165964864028791762685907388441736585281647038050275593770070177333539099524377446449625545588843927348462641199227107774300182110955058619913256890544803380406786182784227446616038188668641707045162002871263850999630208096374375596466183568760894750557028908867318963025338121846654836243383832900326965395482203425317531524538239299576295516313653922087698722347807182040670662261669272893235519246478555211572889126355505317251743579884987423206696233071755298084531015049777684509285467540558191728095648534932901022707953982346426168388082360827854337951381240451751374761379664634972735656485825069132559378624984098396497238482880336947113645495048683607148697058484617427396180829547763222934514448001661325736534648649985210399761516082233558830856356954460602861853454226720836442803659593001431466280072375640223836628730238447188353592424521003479964033993838738141399237973400319351008701989206341883330939343661430031170943959019335837315525218848191211960853164952048363202192973707884353695076957655155444623074810223245898663356903206616300464139463373576172321156521026685313786776793676081909018509319039048942705120967940190084411614785592830203038854590389548223658065814566053767471476166347048683212178479465825061985878922743053792877044837476870972051616711097940714033897328645071842633864867229526330638003230986883517980150749834393525042084722328238293213710310622422712768201548899362924111044302774875955749082299384153996863947120500302132144738116556922602665264621413011852266728733701962878190338571336411626805610896540099686710067902025614583670130853252540781867067828371475495955336653614376358558193577833006732823121412890389751268333530711966809782431385675158543008660828297465583333471429119819518774546520990832186302255906697200362993283602416050032919362880581892391899891675208293394918064326032344123853849729479916157832494065243654097838139556389407459914039670231444950644794748577977889915000842101311119944619763470173058470982628508266186892207489273435488766212067657128205833638607514894971405120744705176713337780908296423148671020950006046620609594721974219440718956776654868222303792719717426821923648533852877417591025187583738344377900524199409480300598311940413790102732788216565247039275959849141125933200017485310957412653038043479124239033268649987672989809329737699601746099148508734132276412520086 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560480_0,cap_relativeHlawka320Band1BoxCap560480_3,cap_relativeHlawka320Band1BoxCap560480_1,cap_relativeHlawka320Band1BoxCap560480_5,cap_relativeHlawka320Band1BoxCap560480_6,cap_relativeHlawka320Band1BoxCap560480_2,cap_relativeHlawka320Band1BoxCap560480_4,cap_relativeHlawka320Band1BoxCap560480_8,cap_relativeHlawka320Band1BoxCap560480_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560481_0 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593147981160988371068171843263548497713335639811656281008508057376530167699423586103534665100110161942107570270518686035796828722411499624043101291106513117730926649595885268019811173505709349798056886168846902146053102148962843520430816222736640 (-3523907156485194265029561/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_1 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593053300565427172953325259242879578887286813975455396508799098737697498444369511206775675289012102846259537066682361648159146395472652957423653990824858202111466786584894564063967341897396119878984151412344971057269492754827770904359770906108033 (-88095358765239627022929/21287500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_2 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592767722009794597371519889588378883751936581482380549853972881622153936323394467024703248812915701814407228845313704319254062185894897529808424307599183427990246325824534703158824831992287367397064368698834998539590941246657232825455375748395264 (-3523534260005380931543187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_3 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592720134266165615280574131519772498344642134898688597042132739328035170002168295135882762406485841865320712609125394029553540225227993667658924809633515512679497282304646685469482085949115239453185803722749312612643341242819243313574567145271425 (-3523487606523230961354759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_4 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592518583111160016418335888367095861923497129550966841369733698881059103771274047322967194618387544379285032363961464175175562311486912450623838666201013378769061788931013633366683226427823827613846747234680600712273288382407375653098954804154497 (-3523289880656307583073973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_5 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592173226848013123802294704182793313646027849381106533670943531229065491664087939641706708480313168878312767320981179030546803466146358156682977456922750676539060182535201657000033533286576245775574242092746609731094275145151951195624299159634049 (-1761475640124547635015393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_6 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592404132894683180321486997478677507827812218017036372654869683618898455133934391347538723490929489270508820960473152907648454750031106079089987593699015053601835227512821706287588285815785192016739615369109230372981348151098294633519819640356995 (-880794422879448837233079/212875000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_7 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592403794284575260641311953901591440613298921101537596449350448881587353787275787135378820882057000815236558118380506300051508173365299039896118347074403810452092259695591298097895221783722660057553736151766757268660360826906810503850351152533633 (-1761588640252201049640393/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_8 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592053150494358156504450183561241524645299607640561983536926875157065398024106509915244422590077931352626979432433730447296977841289457184241853985872408805840374903961268320944930912527147593227795444767794001560033237522198478820652897941663873 (-3522833470985526456023973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_9 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592052733743456072789416631826621237227868389436507430628521571987415842113101753663249201200826309883966687804659442320467314975911107528232950696755399942585088666203632117310773626417123613469659558721019080840762490316406354340709305767231617 (-1761416513191241533328757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_10 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593099507821693299871147780354736607115191867103737768504938564557253363496680181116224258685690122775184933516507851016950384882349145797064628916697569265442130768062885750466013699599015175589737965402324002693773846054128153844479656805351552 (-1761929811699586243418187/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_11 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592886730439262390414296767957452340988099997785130821762967423180368113346393006412990422519227673728445389559937470511401214534131544492809132456443526796893430456543969841955532123516856539809845018350107800875421636336116922593368641811214594 (-3523650965929300250693187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_12 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592298694916462671590887807167480367616613636119737435293144054188894622795035222009952792460012878843479540672477823437710238922451816503775468226142429274699344294319868905900058727326056558456555047277474265770728090860620420806592457874235523 (-3523074303264842670323973/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_13 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593363233001899765669965155205195167289106163904566621220368649459852857171509412342854441643877277301170421366220062897632763951067198287979070192497946446900151315766311846203578280372632021999500082358260405756595652657468790174395790357393670 (-3524118303926312669693187/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_14 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593441035185926739639903438051898385801843857486488566073678469773735051020012486854594043680427629889098183440250925609243943529559215697125153493491824529692069332534279583361574299725117392967174683886784461284489409825817799652778712507314438 (-3524194558216048471104759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_15 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593049758182760496667546308712526090157946107050832311147484815552533795697218804720210568325350089098932079361722124687705217510305428802036734333754501253335378813590610438356890926359428612178244337895947588782770206371516736275150963745714438 (-3523810879621976458254759/851500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_16 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592480346215896022049398955383474768232019956425384384179220072307604464055335220979285498861261692408320261202238186567527401739193083195972132668379053749842536504280406033986985360038700976651641413932391568581380746033966880769028412247728256 (-704650483203095929993983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_17 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592221830421964848842952166655771835713535886007718055815834403364583385247016710471153374547463102501262950592200596076050480046569186967280579572959245232315537874602022987218167212310579384108782791705998888387821176451088228998814631983870083 (-1761499430939523180503757/425750000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_18 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593136390276524540693453231920613794193242283496013501772086758460801840465618320508106045971560420831147742312834940601945131728546272455045319825911421576695784407363778955784627178684428776120768999277250619146231275101500131544863101044879622 (-704779168569218344393983/170300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_19 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3593005869103387830429473565425280776364408665700977821885092617025412448777483631875307543262653042181103425917287718313024629709020798770781608184949306174394007511204132261095974800866442206517406787804569585016530563050890138572915570811564294 (-440470976300262013622091/106437500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560481_20 : ReplayLeaf 124 9 := (decodeReplayLeaf 16 3592686924428658192443941183124596220064662793646237689977185202078601853506016413234231344784676353284950748545715037474769701870344338151413694527085278276481428467167292257876563367368510113494534911648722690568096658245632271798113115027763463 (-70469099587969046721/17030000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560481 : ChartTree 124 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_3)))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_5)))
        (.split 2 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_7))
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_9))))
      (.split 1 false
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_11))
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_12))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_13)
              (.leaf leaf_relativeHlawka320Band1BoxCap560481_14))
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_15)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_16)
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_17))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_18)
            (.leaf leaf_relativeHlawka320Band1BoxCap560481_19)))))
    (.leaf leaf_relativeHlawka320Band1BoxCap560481_20)

private def supportIndex_relativeHlawka320Band1BoxCap560481 {n : ℕ} (start : ℕ) (h : start+n≤124)
    (j : Fin n) : Fin 124 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560481_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560481.support (supportIndex_relativeHlawka320Band1BoxCap560481 0 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560481_through124 : ∀ j : Fin 60, ((model_relativeHlawka320Band1BoxCap560481.support (supportIndex_relativeHlawka320Band1BoxCap560481 64 (by decide) j)).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560481 : ∀ j, ((model_relativeHlawka320Band1BoxCap560481.support j).witness).Valid supportGridRelative263d80n64 (263/183:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560481 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560481_through64 a
    rwa [hEq] at hValid
  by_cases ht124 : j.val<124
  · let a : Fin 60 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560481 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560481_through124 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560481_0_valid : leaf_relativeHlawka320Band1BoxCap560481_0.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560481_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_1_valid : leaf_relativeHlawka320Band1BoxCap560481_1.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560481_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_2_valid : leaf_relativeHlawka320Band1BoxCap560481_2.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560481_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_3_valid : leaf_relativeHlawka320Band1BoxCap560481_3.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560481_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_4_valid : leaf_relativeHlawka320Band1BoxCap560481_4.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560481_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_5_valid : leaf_relativeHlawka320Band1BoxCap560481_5.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560481_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_6_valid : leaf_relativeHlawka320Band1BoxCap560481_6.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560481_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_7_valid : leaf_relativeHlawka320Band1BoxCap560481_7.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560481_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_8_valid : leaf_relativeHlawka320Band1BoxCap560481_8.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560481_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_9_valid : leaf_relativeHlawka320Band1BoxCap560481_9.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560481_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_10_valid : leaf_relativeHlawka320Band1BoxCap560481_10.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560481_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_11_valid : leaf_relativeHlawka320Band1BoxCap560481_11.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560481_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_12_valid : leaf_relativeHlawka320Band1BoxCap560481_12.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560481_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_13_valid : leaf_relativeHlawka320Band1BoxCap560481_13.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560481_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_14_valid : leaf_relativeHlawka320Band1BoxCap560481_14.Valid model_relativeHlawka320Band1BoxCap560481 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560481_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_15_valid : leaf_relativeHlawka320Band1BoxCap560481_15.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560481_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_16_valid : leaf_relativeHlawka320Band1BoxCap560481_16.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560481_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_17_valid : leaf_relativeHlawka320Band1BoxCap560481_17.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560481_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_18_valid : leaf_relativeHlawka320Band1BoxCap560481_18.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560481_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_19_valid : leaf_relativeHlawka320Band1BoxCap560481_19.Valid model_relativeHlawka320Band1BoxCap560481 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560481_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560481_20_valid : leaf_relativeHlawka320Band1BoxCap560481_20.Valid model_relativeHlawka320Band1BoxCap560481 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560481) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560481_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560481 : tree_relativeHlawka320Band1BoxCap560481.Valid model_relativeHlawka320Band1BoxCap560481 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560481_0_valid,leaf_relativeHlawka320Band1BoxCap560481_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560481_2_valid,leaf_relativeHlawka320Band1BoxCap560481_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560481_4_valid,leaf_relativeHlawka320Band1BoxCap560481_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560481_6_valid,leaf_relativeHlawka320Band1BoxCap560481_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560481_8_valid,leaf_relativeHlawka320Band1BoxCap560481_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560481_10_valid,leaf_relativeHlawka320Band1BoxCap560481_11_valid⟩,leaf_relativeHlawka320Band1BoxCap560481_12_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560481_13_valid,leaf_relativeHlawka320Band1BoxCap560481_14_valid⟩,leaf_relativeHlawka320Band1BoxCap560481_15_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560481_16_valid,leaf_relativeHlawka320Band1BoxCap560481_17_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560481_18_valid,leaf_relativeHlawka320Band1BoxCap560481_19_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560481_20_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560481 (p : ℝ) (hpa : (131/40 : ℝ)≤p) (hpb : p≤(263/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560481.orders model_relativeHlawka320Band1BoxCap560481.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560481,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560481.orders model_relativeHlawka320Band1BoxCap560481.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560481.orders model_relativeHlawka320Band1BoxCap560481.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560481.caps j).Valid (131/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560480_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560480_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560481.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560481.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560481,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560481.signs i (model_relativeHlawka320Band1BoxCap560481.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560481 p (131/40 : ℝ) (263/80:ℚ) (263/183:ℚ) supportGridRelative263d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative263d80n64,support_relativeHlawka320Band1BoxCap560481,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560481 valid_relativeHlawka320Band1BoxCap560481
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (131/40 : ℝ)≤p) (hb : p≤(263/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (202642597/170300000 : ℝ) (191270949/85150000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560480 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560481 p ha hb X h he ht

#print axioms solution
