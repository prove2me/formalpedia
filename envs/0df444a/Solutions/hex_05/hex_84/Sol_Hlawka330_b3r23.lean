-- Prove2me | solution 1 for Hlawka330.b3r23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:10:15.513682+00:00
-- url     : https://prove2.me/submissions/d857fbbf-a013-4b8d-a193-0981d0e37b8f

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

def gridExponentsRelative1109d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220315100186, 10220315100189), (10442009228771, 10442009228774), (10665069926449, 10665069926452),
  (10889485031352, 10889485031355), (11115242667658, 11115242667661), (11342331234809, 11342331234812), (11570739397274, 11570739397277),
  (11800456074836, 11800456074839), (12031470433364, 12031470433367), (12263771876044, 12263771876047), (12497350035034, 12497350035037),
  (12732194763517, 12732194763520), (12968296128140, 12968296128143), (13205644401799, 13205644401802), (13444230056761, 13444230056764),
  (13684043758097, 13684043758100), (13925076357415, 13925076357418), (14167318886868, 14167318886871), (14410762553429, 14410762553432),
  (14655398733409, 14655398733412), (14901218967218, 14901218967221), (15148214954338, 15148214954341), (15396378548520, 15396378548523),
  (15645701753164, 15645701753167), (15896176716903, 15896176716906), (16147795729357, 16147795729360), (16400551217058, 16400551217061),
  (16654435739538, 16654435739541), (16909441985571, 16909441985574), (17165562769561, 17165562769564), (17422791028060, 17422791028063),
  (17681119816433, 17681119816436), (17940542305634, 17940542305637), (18201051779112, 18201051779115), (18462641629822, 18462641629825),
  (18725305357353, 18725305357356), (18989036565154, 18989036565157), (19253828957861, 19253828957864), (19519676338716, 19519676338719),
  (19786572607082, 19786572607085), (20054511756036, 20054511756039), (20323487870052, 20323487870055), (20593495122760, 20593495122763),
  (20864527774775, 20864527774778), (21136580171610, 21136580171613), (21409646741646, 21409646741649), (21683721994177, 21683721994180),
  (21958800517514, 21958800517517), (22234876977152, 22234876977155), (22511946113993, 22511946113996), (22790002742627, 22790002742630),
  (23069041749670, 23069041749673), (23349058092144, 23349058092147), (23630046795920, 23630046795923), (23912002954194, 23912002954197),
  (24194921726025, 24194921726028), (24478798334899, 24478798334902), (24763628067356, 24763628067359), (25049406271636, 25049406271639),
  (25336128356383, 25336128356386), (25623789789378, 25623789789381), (25912386096304, 25912386096307), (26201912859560, 26201912859563),
  (26492365717093, 26492365717096)
]

def supportGridRelative1109d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1109d320n64[i.val]!⟩

theorem supportGridValidRelative1109d320n64 : supportGridRelative1109d320n64.Valid (1109/789:ℚ) (1109/789:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (277/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2216310735391/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (60707202747/400000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12216310735391/10000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12216310735391/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(277/80:ℚ)) ⟨12216310735391, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6866995402033/5000000000000 : ℝ) ^ (277/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6866995402033/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(277/80:ℚ)) ⟨6866995402033, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (277/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2406344963/1911300000:ℚ),(3362896347/1592750000:ℚ),(727283/1000000:ℚ),(2216310735391/10000000000000:ℚ),(60707202747/400000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0230_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_0_valid : cap_relativeHlawka330Band3Box0230_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_1_valid : cap_relativeHlawka330Band3Box0230_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_1) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_2_valid : cap_relativeHlawka330Band3Box0230_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_2) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(43087/25000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_3_valid : cap_relativeHlawka330Band3Box0230_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_3) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_4_valid : cap_relativeHlawka330Band3Box0230_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_5_valid : cap_relativeHlawka330Band3Box0230_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_5) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_6_valid : cap_relativeHlawka330Band3Box0230_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_6) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0230_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0230_7_valid : cap_relativeHlawka330Band3Box0230_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0230_7) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0230 : ChartReplay 64 48 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1109d320n64 (by decide) (1109/789:ℚ) 2530732717337731835416611025459397687420311834039804974030060511621136529652883670611960044659655464134040028319003501374644150519783705040340428242779229752763887893508977047027030014521210527614124588542045332804921649308940835754680829741303355526725615575178799020751864916519794591903116085432291514761299146556673086584301672582859220306467505564670598999225285268063639641645662583732716830487432963653166860241307638724861319570944671635458065632961506566728977610807846254228856459432358750605926981022363199811049159243598823986441585988525836555460599390045323905826311403617631387251487450784231847241642933260920553363721757666176553586801224190764907626007889711573331510977104377237570954568868566971647176445389864858549338666140551119962666675716982864570271482608837807631157315595841006309585772708651133907919715738485655223167756943765306084367116418822142029488513293428717880239375982250788497024109786042854821363118856188833642527064336352877156296730209636518881020273739835200635676424426477499996441031056350128983133330358701543040668441978977143436527935080387454040685976376845287104097058727727322685347296122545084540004860360324898087383510583968172307085347822857596275372974928224978798281384068778351672905 j.val
  caps := ![cap_relativeHlawka330Band3Box0230_0,cap_relativeHlawka330Band3Box0230_1,cap_relativeHlawka330Band3Box0230_2,cap_relativeHlawka330Band3Box0230_3,cap_relativeHlawka330Band3Box0230_4,cap_relativeHlawka330Band3Box0230_5,cap_relativeHlawka330Band3Box0230_6,cap_relativeHlawka330Band3Box0230_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0230_0 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3953592840951240988574038638920734109623322770691151799961898308323466038785517646634092931368161201629613183891382722460270237978090061744482262686224607525203363153514872904157368447532410452478198008319219898535559951151053582246732191115100416 (-3626387975334504168050913/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_1 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3949059138122441539381274057626564429291210870853946084775879778124976616459375450526726721016008887127786002381675945872573874422697223532488975924309298539966795238652223236227823624810374706870129480910425223154431783583729138104089014221631617 (-3622229493410640253561707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_2 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3948455474440815524954267472186404243257938352772013841726658880110694875281671441474343931627522667571736951026446654272447679219129801695367804898242790607882415943978897935036134021199971514598585576649239158484535382373024168925096183421583616 (-3621675775203969285249207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_3 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3953167676890350909077720075106237088606209456107330516744785809257590322945695520053774000944146009633909068506812136600688445646046952687879717376143486612954084040093702261154531450289507006038493744919783947281973526604880869757118447521747074 (-3625997967193130071486707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_4 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3951031906658113209845266586213851089559298407227209585319220862195301448114572727631300476722483294741712086013190172513833169820552128283816262443448804162235679584293413920888313204123711595177392544017572393152871748727553285146773012312621185 (-906009732508107736783059/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_5 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3953416112521838609438221813459306159790058881218707564298618144651620917731128851788176762248433449335791675844869586945318862363877292730294211932974754102799731745713353781956829622447859072519090127031732315658320341153547432951008463409496324 (-3626225852262134926650243/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_6 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3953422494020026372734711800415339300379881700325582715078825931363094412788465845174707008262158790772839291147185904772681396464946796948143522604250015922901566316421487788585141720224892788782661214088675231173936196093128577170450722369233024 (-3626231735756971605174207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_7 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3949880449962666532805577853885499832214745504764796485558960189547142236697709315100996186702667906940128278862217918331977957915041703380622832382336158097043430780362487122455729374194826277323387726019472836342117825960908694890208711067476096 (-3622982842426161424835001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_8 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3949679471840151225782846184060161237505776040698076808204972202861760743910358768340403784066722622612434299009539761233933517559327643862580124962947625681126351645154799631688099888695434279848075463748173172551708575125967541575499709076324615 (-3622798488749503956710001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_9 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3952403095266668489523094129636319633491222404102023384141351662440853363172697395714752717878161041721021292265950173111826287801352150424059878736374287900990076801556625548999582155620095910746177788065078272018894236914929726300443936148627584 (-906324176789801391895559/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0230_10 : ReplayLeaf 48 8 := (decodeReplayLeaf 16 3952807369688592989585616846814860039917325208971676305436917341089090297189535863446147518472884632205538168658239650573931303069317300520956236980456129056930846402096666273433635574241890968753768009324467618973911297198097777370061564388425991 (-3625667496352128817248537/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0230 : ChartTree 48 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0230_0)
              (.leaf leaf_relativeHlawka330Band3Box0230_1))
            (.leaf leaf_relativeHlawka330Band3Box0230_2))
          (.leaf leaf_relativeHlawka330Band3Box0230_3))
        (.leaf leaf_relativeHlawka330Band3Box0230_4))
      (.leaf leaf_relativeHlawka330Band3Box0230_5))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0230_6)
            (.leaf leaf_relativeHlawka330Band3Box0230_7))
          (.leaf leaf_relativeHlawka330Band3Box0230_8))
        (.leaf leaf_relativeHlawka330Band3Box0230_9))
      (.leaf leaf_relativeHlawka330Band3Box0230_10))

private theorem support_relativeHlawka330Band3Box0230 : ∀ j, ((model_relativeHlawka330Band3Box0230.support j).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band3Box0230_0_valid : leaf_relativeHlawka330Band3Box0230_0.Valid model_relativeHlawka330Band3Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0230_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_1_valid : leaf_relativeHlawka330Band3Box0230_1.Valid model_relativeHlawka330Band3Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0230_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_2_valid : leaf_relativeHlawka330Band3Box0230_2.Valid model_relativeHlawka330Band3Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0230_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_3_valid : leaf_relativeHlawka330Band3Box0230_3.Valid model_relativeHlawka330Band3Box0230 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0230_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_4_valid : leaf_relativeHlawka330Band3Box0230_4.Valid model_relativeHlawka330Band3Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0230_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_5_valid : leaf_relativeHlawka330Band3Box0230_5.Valid model_relativeHlawka330Band3Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0230_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_6_valid : leaf_relativeHlawka330Band3Box0230_6.Valid model_relativeHlawka330Band3Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0230_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_7_valid : leaf_relativeHlawka330Band3Box0230_7.Valid model_relativeHlawka330Band3Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0230_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_8_valid : leaf_relativeHlawka330Band3Box0230_8.Valid model_relativeHlawka330Band3Box0230 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band3Box0230_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_9_valid : leaf_relativeHlawka330Band3Box0230_9.Valid model_relativeHlawka330Band3Box0230 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0230_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0230_10_valid : leaf_relativeHlawka330Band3Box0230_10.Valid model_relativeHlawka330Band3Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0230_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0230 : tree_relativeHlawka330Band3Box0230.Valid model_relativeHlawka330Band3Box0230 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0230_0_valid,leaf_relativeHlawka330Band3Box0230_1_valid⟩,leaf_relativeHlawka330Band3Box0230_2_valid⟩,leaf_relativeHlawka330Band3Box0230_3_valid⟩,leaf_relativeHlawka330Band3Box0230_4_valid⟩,leaf_relativeHlawka330Band3Box0230_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0230_6_valid,leaf_relativeHlawka330Band3Box0230_7_valid⟩,leaf_relativeHlawka330Band3Box0230_8_valid⟩,leaf_relativeHlawka330Band3Box0230_9_valid⟩,leaf_relativeHlawka330Band3Box0230_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0230 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(1109/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0230.orders model_relativeHlawka330Band3Box0230.signs := by
    simpa only [model_relativeHlawka330Band3Box0230,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0230.orders model_relativeHlawka330Band3Box0230.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0230.orders model_relativeHlawka330Band3Box0230.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0230.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0230_0_valid
    · exact cap_relativeHlawka330Band3Box0230_1_valid
    · exact cap_relativeHlawka330Band3Box0230_2_valid
    · exact cap_relativeHlawka330Band3Box0230_3_valid
    · exact cap_relativeHlawka330Band3Box0230_4_valid
    · exact cap_relativeHlawka330Band3Box0230_5_valid
    · exact cap_relativeHlawka330Band3Box0230_6_valid
    · exact cap_relativeHlawka330Band3Box0230_7_valid
  have hExtra : model_relativeHlawka330Band3Box0230.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0230.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0230,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0230.signs i (model_relativeHlawka330Band3Box0230.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0230 p (277/80 : ℝ) (1109/320:ℚ) (1109/789:ℚ) supportGridRelative1109d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1109d320n64,support_relativeHlawka330Band3Box0230,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0230 valid_relativeHlawka330Band3Box0230
private def cap_relativeHlawka330Band3Box0231_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(15647/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0231_0_valid : cap_relativeHlawka330Band3Box0231_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0231_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(677227461/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(677227461/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0231_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(49991178391/50000000000:ℚ),(62717/20000000:ℚ),(172431/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0231_2_valid : cap_relativeHlawka330Band3Box0231_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0231_2) (p:=(277/80:ℚ)) (caps:=![⟨(677227461/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(677227461/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0231 : ChartReplay 64 98 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1109d320n64 (by decide) (1109/789:ℚ) 70302670868052319767656931393449984148004806184843357421577701788315556084570547594836986625268091519792842212664198028939169572983906257359686612563691812802924230278960163284609353353991479683508580642059549971091048883465707676974396440229121959933546512340640980716603587536809557599499036727122078980576108906890003526978844638458758931406816317899016618466333570827492730445182446006634671929108912136402707032998379353202164961014451517817018915228109913532014999544286330197339399196531319743033530906811415209288936374977171765577596743676947762306328183392599220647323108844977287264363331432999589752538183504474130162905102689475506004717836386194871957370201699555973997606653966995179956961483758158070332978578469977256406812312343024081182112279864847346499850266200234218210737133584766159786052807313692188904128014771533704675850749412437828766134284065499482544683724481524200673026097527477633253434583556375404811000213424768076254008341308854561975179640271876292010593238902204675508606845952274959119085393528307074529830836053858331310034207521317698476121718007506508944140178803829086857213603058019434502941542047681271186302820650574174508165239170887489779503338097838936589443947319297609662161603275594429435096708329790530327028343768585205951366727147356116875368406486081536843588310586593719905532618683509914560110638886154457756297236564162123681669523862897050543461854037327152568461196388529658927853775447850900440619405991709129904890032791862799875253776250587623287630850914202851424451619358234582197154420311692322089543938098502091849400520681390796818063174392959608965177742548814031593974573647359091128512043842353648616625073796763142305593189928679587353664087730008959597645216932605774884587784109444949312612389708085479646945407535573715596713007237934913112362585488939860127729847368109555875091906619494256465102895164492477760747266886289584056365504241756105410662024880276607392549259886792463161790099028568120552128089030694243557981619530674713518660347083445942162136634404450736205217110031190588256422824806648755711377636183503615790495263693472906523982087026307730335177340974488714828373166734658792733531938774269375484530983166606032651152644285432236155551547815478667170691357918044364780951202555049455638029914347463661408635693099549841719596971817157431320166223736243744191128498092182242001640891178955552713267049647020556634900585057200436545751604045507274407010643096797028187638214591699437655135025859653323211391652813910391320794089435088015077 j.val
  caps := ![cap_relativeHlawka330Band3Box0231_0,cap_relativeHlawka330Band3Box0230_0,cap_relativeHlawka330Band3Box0231_2,cap_relativeHlawka330Band3Box0230_3,cap_relativeHlawka330Band3Box0230_1,cap_relativeHlawka330Band3Box0230_2,cap_relativeHlawka330Band3Box0230_7,cap_relativeHlawka330Band3Box0230_6,cap_relativeHlawka330Band3Box0230_5,cap_relativeHlawka330Band3Box0230_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0231_0 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3952201830627907140585051269130860177162403371424464905820527375145280105450851278407666736653844022031422790796500503624140783018235149091904768113216428696320532675903106465290994532158423562214032377147500650081745722355680911702524521761661057 (-3625112080264580779588413/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_1 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953916421979755626933408135287650637467126891024804626848338533814532740735315849587633557209427434749655367518683543241249307956346545061194147817308427613686911627495142427605152110870424681699347907323454949114166213250510637814859995693039874 (-1813342391184112932035721/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_2 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3949971405847040094249733131123399133643826028242909123900993548860861715548801512641390414411325783272454502770116765890264954055461374749866259294279549972874097847806235314037852667180514535046960225583161391767923665428161122081389624710250753 (-7076301281788458572353/1555419921875000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_3 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953058618388669831619650984231883340415097800587964520021435008089056065235990722041759043127207787586522688591007545534851087956972923078802682233356820879015893015897282588795353526344390223941879731164480572542210798500035387252656529742610689 (-3625897949937387616561707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_4 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3949783190720899456728039818591980484599338848673596621416132461750761548894017912121388270404510687374236203142068980632605688405722526589135367614755655186633014004687517686220718936253978514985963372968787016405403976230842346541122524623257857 (-3622893616422138717672501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_5 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953201173244104012983158968127017743427573555149640430770910731850431307183332092765151918459875681121736072476166743511615480474348866318407966689238972143519099289302233052589378471288107531522970026696754786324785532174632068063797651457351808 (-3626028718984576902024207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_6 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3952659032414393267204980202661096680022551833199285866812814170001037077730929312697744726390687121973335592407754748466188749126741194654847832899019981468835069185823138328193984634785452249362751318420672427777774572384337678758468315438678144 (-906382858564263684258059/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_7 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3951397527433872581222949939371220036125356380268168703672927434598076066610422001379823785167232734327276907677443556960985531132747946314377242912851247209003068719365434379998323134130438720830531455982832732966655589798156856135440046673277056 (-3624374352521853200360001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_8 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953264102630313921717197252153666585490290947488476428267808062365698586084047112584500372798054924856223630830767395718379341988298272299390883499380537610384446618251939017400963117550496030556750992564165042987738029440458740757510573552943361 (-3626086385325621241036707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_9 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953303850247597208169429424438667641412270654219927813814003474219517661203182854973696045348796241263041009389587230074220900517945080740780839673817528281406798370688549041496081466645933826741777773671824255235761489383333818478850195961004292 (-3626122852615236031804471/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_10 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953187654886718686564531996344608061747727762632082097135795751887165891175804665260164703428073306638348594344351991687538786477192489043048125747209150584808921974611300664671086501848842195643706374990378415353634447717720470074357081291997445 (-1813008149619911675061129/398187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_11 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953835546257825842743233659470184485597986265808569214847246496324656702491242065283900905773360274874038564047928179854219974174416036130051728722960296500240994303043949854552370624282888138556900045632424372866018373130096532443082879177212034 (-3626610627108988046979471/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_12 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3953130690247793977301529712851541688927665741004723260684188670928346385970387343529508658757616015670121158490704833002457796100017614716347555226363552619694233695326951736185124000170178019838619104633492569122559041639334205240512981988139138 (-3625964042898986219060001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_13 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3951418833823740399391461199512081123615905579327892316738608597380873655630230666225134460985494907285070440226136107650890498359528652550549246703582722550830511689282976788938788720798881585948582149714394351776113198873656929098361143756316802 (-362439392909824331820553/79637500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0231_14 : ReplayLeaf 98 10 := (decodeReplayLeaf 16 3952978263605367545228571813822953275022662969427036758814961726591917550670733054814483980459082807885191448641358665328191640856064634748501663360138751288920939254752256804226019755444081255971082281846653907273102173196433511633505015320367234 (-3625824280416322789848537/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0231 : ChartTree 98 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band3Box0231_0)
                (.leaf leaf_relativeHlawka330Band3Box0231_1))
              (.leaf leaf_relativeHlawka330Band3Box0231_2))
            (.split 1 true
              (.leaf leaf_relativeHlawka330Band3Box0231_3)
              (.leaf leaf_relativeHlawka330Band3Box0231_4)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0231_5)
              (.leaf leaf_relativeHlawka330Band3Box0231_6))
            (.leaf leaf_relativeHlawka330Band3Box0231_7)))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0231_8)
          (.leaf leaf_relativeHlawka330Band3Box0231_9)))
      (.leaf leaf_relativeHlawka330Band3Box0231_10))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0231_11)
          (.leaf leaf_relativeHlawka330Band3Box0231_12))
        (.leaf leaf_relativeHlawka330Band3Box0231_13))
      (.leaf leaf_relativeHlawka330Band3Box0231_14))

private def supportIndex_relativeHlawka330Band3Box0231 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0231_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0231.support (supportIndex_relativeHlawka330Band3Box0231 0 (by decide) j)).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0231_through98 : ∀ j : Fin 34, ((model_relativeHlawka330Band3Box0231.support (supportIndex_relativeHlawka330Band3Box0231 64 (by decide) j)).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0231 : ∀ j, ((model_relativeHlawka330Band3Box0231.support j).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0231 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0231_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0231 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0231_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0231_0_valid : leaf_relativeHlawka330Band3Box0231_0.Valid model_relativeHlawka330Band3Box0231 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0231_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_1_valid : leaf_relativeHlawka330Band3Box0231_1.Valid model_relativeHlawka330Band3Box0231 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0231_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_2_valid : leaf_relativeHlawka330Band3Box0231_2.Valid model_relativeHlawka330Band3Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0231_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_3_valid : leaf_relativeHlawka330Band3Box0231_3.Valid model_relativeHlawka330Band3Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band3Box0231_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_4_valid : leaf_relativeHlawka330Band3Box0231_4.Valid model_relativeHlawka330Band3Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0231_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_5_valid : leaf_relativeHlawka330Band3Box0231_5.Valid model_relativeHlawka330Band3Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0231_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_6_valid : leaf_relativeHlawka330Band3Box0231_6.Valid model_relativeHlawka330Band3Box0231 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0231_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_7_valid : leaf_relativeHlawka330Band3Box0231_7.Valid model_relativeHlawka330Band3Box0231 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0231_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_8_valid : leaf_relativeHlawka330Band3Box0231_8.Valid model_relativeHlawka330Band3Box0231 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0231_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_9_valid : leaf_relativeHlawka330Band3Box0231_9.Valid model_relativeHlawka330Band3Box0231 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0231_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_10_valid : leaf_relativeHlawka330Band3Box0231_10.Valid model_relativeHlawka330Band3Box0231 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0231_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_11_valid : leaf_relativeHlawka330Band3Box0231_11.Valid model_relativeHlawka330Band3Box0231 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0231_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_12_valid : leaf_relativeHlawka330Band3Box0231_12.Valid model_relativeHlawka330Band3Box0231 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0231_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_13_valid : leaf_relativeHlawka330Band3Box0231_13.Valid model_relativeHlawka330Band3Box0231 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0231_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0231_14_valid : leaf_relativeHlawka330Band3Box0231_14.Valid model_relativeHlawka330Band3Box0231 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0231) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band3Box0231_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0231 : tree_relativeHlawka330Band3Box0231.Valid model_relativeHlawka330Band3Box0231 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0231_0_valid,leaf_relativeHlawka330Band3Box0231_1_valid⟩,leaf_relativeHlawka330Band3Box0231_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0231_3_valid,leaf_relativeHlawka330Band3Box0231_4_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0231_5_valid,leaf_relativeHlawka330Band3Box0231_6_valid⟩,leaf_relativeHlawka330Band3Box0231_7_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0231_8_valid,leaf_relativeHlawka330Band3Box0231_9_valid⟩⟩,leaf_relativeHlawka330Band3Box0231_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0231_11_valid,leaf_relativeHlawka330Band3Box0231_12_valid⟩,leaf_relativeHlawka330Band3Box0231_13_valid⟩,leaf_relativeHlawka330Band3Box0231_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0231 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(1109/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0231.orders model_relativeHlawka330Band3Box0231.signs := by
    simpa only [model_relativeHlawka330Band3Box0231,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0231.orders model_relativeHlawka330Band3Box0231.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0231.orders model_relativeHlawka330Band3Box0231.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0231.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0231_0_valid
    · exact cap_relativeHlawka330Band3Box0230_0_valid
    · exact cap_relativeHlawka330Band3Box0231_2_valid
    · exact cap_relativeHlawka330Band3Box0230_3_valid
    · exact cap_relativeHlawka330Band3Box0230_1_valid
    · exact cap_relativeHlawka330Band3Box0230_2_valid
    · exact cap_relativeHlawka330Band3Box0230_7_valid
    · exact cap_relativeHlawka330Band3Box0230_6_valid
    · exact cap_relativeHlawka330Band3Box0230_5_valid
    · exact cap_relativeHlawka330Band3Box0230_4_valid
  have hExtra : model_relativeHlawka330Band3Box0231.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0231.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0231,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0231.signs i (model_relativeHlawka330Band3Box0231.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0231 p (277/80 : ℝ) (1109/320:ℚ) (1109/789:ℚ) supportGridRelative1109d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1109d320n64,support_relativeHlawka330Band3Box0231,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0231 valid_relativeHlawka330Band3Box0231
private def model_relativeHlawka330Band3Box0232 : ChartReplay 64 71 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1109d320n64 (by decide) (1109/789:ℚ) 35941903878417416839667016905986177315109254029433044591774053547861219256888400660988235274932822697192157281317162693563167933792966487811988916757011326360711239787078389622386006444971059443023154894305662804488283498231828466431049159216611146434946728112787381078176156163318917898908297987634583554627773328858763414362334192308581304818571863446093755730262030562479133435954345405174922950631388377065624446773221941068929892806985720434805858919573626687465896685332610549687096780556539707403313682396100630639487875984271339240883141175036843853430598536928155061427543130400371421098330568120951451122036149059001085844536211287725146078532397797290094169236467867611228067061181589098992971127069903420434482448308944717596495716790919760469553830604897229277780696736017525688171738074458689747517675760614073511859911754418757281989049053488235181533503897695574428215270958833128038878928922678416468692250288568846554862659680085841242731189630587853091971297117385520249448593898378149650311613376255318924709587680639933309806595006095917115917929956578513263187634021509879304569492538519874698295050922281220864041054970284734514907924771522690017390713043608771671266429649636168983432223529485436739014350873624052555859972721918415282846605022377411553108448543332759872679585973373416902677524791993219598300925884574615457452993785773881270236747955856612730810875187568017455737808560208866239175263722985518022138010947964215012620307018304734002258689438046301577845825004933975536447302344227521659542156922496064500554727409090159421972991664678355978700654643398105451543572965424160102494663664567706082820311173376910757252124737375393957742002798065655721718108173940915590233889074104952495811248403345299147224248480270150223218890965712780347049756602850224010741433270732961292759012010121921326701 j.val
  caps := ![cap_relativeHlawka330Band3Box0230_0,cap_relativeHlawka330Band3Box0230_1,cap_relativeHlawka330Band3Box0230_2,cap_relativeHlawka330Band3Box0230_3,cap_relativeHlawka330Band3Box0230_4,cap_relativeHlawka330Band3Box0230_5,cap_relativeHlawka330Band3Box0230_7,cap_relativeHlawka330Band3Box0230_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0232_0 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953908764181930656513239905153019352016132417373863120783249496976688990811555641355836532655705520484715683470881260507806923295916702684816394656907574040081035115055179549910833117320426442795532793202312086126001433583659957533947168509509888 (-3626677714832425814191971/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_1 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3950270398572333133465408864201954743039467126211621638163492704596653384180393536628553999608046826102514843416464065096358968959715316581550866717488141011780956123783620803590655829869113000831351866780725621000650600554281025570983701310456064 (-3623340497860674560911707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_2 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953821402774086830265087993787095684852371625763256084554234513591996211431034633593527985820625171984453369464982381204051025986340942992462712947500807125309417929215843985172187737451291636832540328729419449689180256988761728361586703465038080 (-3626597607998294765874207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_3 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953625034958424895981564887678934256869645224521130449218458944169603079720514917578832721511420115857855867014018767543572281798022627413330976537786859869639190980425030077587462224098925338042463419636596403510110603623854114246144841403019394 (-226651095023679576524671/49773437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_4 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953404860247482871047752439823105315015348009160795588479367180139700315707355767775243108252732351689770984984979553484879238437596128396174779551744501290493425700014168046697428640992567273179400455523274858165665393257960590162165631696879876 (-226638473838223192837171/49773437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_5 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953478885626461023173117208726511020647763306328425070899592954000281766058973565030359279480111955100411221958749015434271507860607541569028753454102189805072465360679959005710643842142577202240891323682948032440687815853532156450088204014514304 (-3626283470522558851186707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_6 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3950745442506813230955435970222301714747670169105759656816999232449866712530326106979550281182977793138095251711657396864213169509514061856954031712396185609779379465816480107161328161929158631885792201208239437097090757955656913286863390846066816 (-3623776195659234351072501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_7 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953507771673359326560127502772979332027057272623712585672850133303337793184980355535627241854077578752901464835072505270208544052845060573351261680314819056779770419704099165920750339653597393313090413629622415061404798934417298825101840716910720 (-3626309969612749634233029/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_8 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953874720842619000785979378570541901915200947800762206203908610894011409474100396274970738010831551478329529841596082423161234226979543235304606779299459253133016006033756264570301054598979686076232178234191327311833567856281775888554015049760896 (-453330813730176373377467/99546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0232_9 : ReplayLeaf 71 8 := (decodeReplayLeaf 16 3953940880048320243508408945447704895399331973261891023326629470845299504589228402909442817018943113367964365487076885963895020991892462910814881348250329044918856064802852150778477103877503736271155791584564170871183564926528260279148485938888967 (-3626707219274356873101279/796375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0232 : ChartTree 71 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band3Box0232_0)
              (.leaf leaf_relativeHlawka330Band3Box0232_1))
            (.leaf leaf_relativeHlawka330Band3Box0232_2))
          (.leaf leaf_relativeHlawka330Band3Box0232_3))
        (.leaf leaf_relativeHlawka330Band3Box0232_4))
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band3Box0232_5)
            (.leaf leaf_relativeHlawka330Band3Box0232_6))
          (.leaf leaf_relativeHlawka330Band3Box0232_7))
        (.leaf leaf_relativeHlawka330Band3Box0232_8)))
    (.leaf leaf_relativeHlawka330Band3Box0232_9)

private def supportIndex_relativeHlawka330Band3Box0232 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0232_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0232.support (supportIndex_relativeHlawka330Band3Box0232 0 (by decide) j)).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0232_through71 : ∀ j : Fin 7, ((model_relativeHlawka330Band3Box0232.support (supportIndex_relativeHlawka330Band3Box0232 64 (by decide) j)).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0232 : ∀ j, ((model_relativeHlawka330Band3Box0232.support j).witness).Valid supportGridRelative1109d320n64 (1109/789:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0232 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0232_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0232 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0232_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0232_0_valid : leaf_relativeHlawka330Band3Box0232_0.Valid model_relativeHlawka330Band3Box0232 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0232_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_1_valid : leaf_relativeHlawka330Band3Box0232_1.Valid model_relativeHlawka330Band3Box0232 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0232_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_2_valid : leaf_relativeHlawka330Band3Box0232_2.Valid model_relativeHlawka330Band3Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0232_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_3_valid : leaf_relativeHlawka330Band3Box0232_3.Valid model_relativeHlawka330Band3Box0232 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0232_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_4_valid : leaf_relativeHlawka330Band3Box0232_4.Valid model_relativeHlawka330Band3Box0232 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0232_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_5_valid : leaf_relativeHlawka330Band3Box0232_5.Valid model_relativeHlawka330Band3Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0232_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_6_valid : leaf_relativeHlawka330Band3Box0232_6.Valid model_relativeHlawka330Band3Box0232 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0232_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_7_valid : leaf_relativeHlawka330Band3Box0232_7.Valid model_relativeHlawka330Band3Box0232 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0232_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_8_valid : leaf_relativeHlawka330Band3Box0232_8.Valid model_relativeHlawka330Band3Box0232 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0232_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0232_9_valid : leaf_relativeHlawka330Band3Box0232_9.Valid model_relativeHlawka330Band3Box0232 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0232) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band3Box0232_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0232 : tree_relativeHlawka330Band3Box0232.Valid model_relativeHlawka330Band3Box0232 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0232_0_valid,leaf_relativeHlawka330Band3Box0232_1_valid⟩,leaf_relativeHlawka330Band3Box0232_2_valid⟩,leaf_relativeHlawka330Band3Box0232_3_valid⟩,leaf_relativeHlawka330Band3Box0232_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0232_5_valid,leaf_relativeHlawka330Band3Box0232_6_valid⟩,leaf_relativeHlawka330Band3Box0232_7_valid⟩,leaf_relativeHlawka330Band3Box0232_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0232_9_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0232 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(1109/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0232.orders model_relativeHlawka330Band3Box0232.signs := by
    simpa only [model_relativeHlawka330Band3Box0232,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0232.orders model_relativeHlawka330Band3Box0232.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0232.orders model_relativeHlawka330Band3Box0232.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0232.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0230_0_valid
    · exact cap_relativeHlawka330Band3Box0230_1_valid
    · exact cap_relativeHlawka330Band3Box0230_2_valid
    · exact cap_relativeHlawka330Band3Box0230_3_valid
    · exact cap_relativeHlawka330Band3Box0230_4_valid
    · exact cap_relativeHlawka330Band3Box0230_5_valid
    · exact cap_relativeHlawka330Band3Box0230_7_valid
    · exact cap_relativeHlawka330Band3Box0230_6_valid
  have hExtra : model_relativeHlawka330Band3Box0232.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0232.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0232,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0232.signs i (model_relativeHlawka330Band3Box0232.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0232 p (277/80 : ℝ) (1109/320:ℚ) (1109/789:ℚ) supportGridRelative1109d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1109d320n64,support_relativeHlawka330Band3Box0232,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0232 valid_relativeHlawka330Band3Box0232
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(1109/320 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0230 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0231 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band3Box0232 p ha hb X h he ht

#print axioms solution
