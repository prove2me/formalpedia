-- Prove2me | solution 1 for Hlawka330.b3r8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:49:09.829124+00:00
-- url     : https://prove2.me/submissions/9367ee15-5d55-4092-a35d-0bf79c90f206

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

def gridExponentsRelative277d80n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220396657283, 10220396657286), (10442174609604, 10442174609607), (10665321387936, 10665321387939),
  (10889824820823, 10889824820826), (11115673022997, 11115673023000), (11342854384579, 11342854384582), (11571357560846, 11571357560849),
  (11801171462517, 11801171462520), (12032285246518, 12032285246521), (12264688307213, 12264688307216), (12498370268053, 12498370268056),
  (12733320973632, 12733320973635), (12969530482118, 12969530482121), (13206989058042, 13206989058045), (13445687165407, 13445687165410),
  (13685615461133, 13685615461136), (13926764788775, 13926764788778), (14169126172537, 14169126172540), (14412690811539, 14412690811542),
  (14657450074341, 14657450074344), (14903395493691, 14903395493694), (15150518761507, 15150518761510), (15398811724064, 15398811724067),
  (15648266377379, 15648266377382), (15898874862786, 15898874862789), (16150629462692, 16150629462695), (16403522596503, 16403522596506),
  (16657546816707, 16657546816710), (16912694805113, 16912694805116), (17168959369238, 17168959369241), (17426333438832, 17426333438835),
  (17684810062527, 17684810062530), (17944382404623, 17944382404626), (18205043741985, 18205043741988), (18466787461062, 18466787461065),
  (18729607055002, 18729607055005), (18993496120886, 18993496120889), (19258448357048, 19258448357051), (19524457560498, 19524457560501),
  (19791517624431, 19791517624434), (20059622535821, 20059622535824), (20328766373102, 20328766373105), (20598943303927, 20598943303930),
  (20870147582996, 20870147582999), (21142373549965, 21142373549968), (21415615627421, 21415615627424), (21689868318919, 21689868318922),
  (21965126207089, 21965126207092), (22241383951802, 22241383951805), (22518636288390, 22518636288393), (22796878025929, 22796878025932),
  (23076104045573, 23076104045576), (23356309298937, 23356309298940), (23637488806532, 23637488806535), (23919637656251, 23919637656254),
  (24202751001895, 24202751001898), (24486824061745, 24486824061748), (24771852117180, 24771852117183), (25057830511332, 25057830511335),
  (25344754647782, 25344754647785), (25632619989291, 25632619989294), (25921422056572, 25921422056575), (26211156427097, 26211156427100),
  (26501818733930, 26501818733933)
]

def supportGridRelative277d80n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative277d80n64[i.val]!⟩

theorem supportGridValidRelative277d80n64 : supportGridRelative277d80n64.Valid (277/197:ℚ) (277/197:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0080_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_0_valid : cap_relativeHlawka330Band3Box0080_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_1_valid : cap_relativeHlawka330Band3Box0080_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(44381/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_2_valid : cap_relativeHlawka330Band3Box0080_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(967937/100000000:ℚ),(8881/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_3_valid : cap_relativeHlawka330Band3Box0080_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(967413/100000000:ℚ),(1758253/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_4_valid : cap_relativeHlawka330Band3Box0080_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_5_valid : cap_relativeHlawka330Band3Box0080_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960506778503/10000000000000:ℚ),(1757301/100000000:ℚ),(1757301/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_6_valid : cap_relativeHlawka330Band3Box0080_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_6) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(3830977041/5000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0080_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0080_7_valid : cap_relativeHlawka330Band3Box0080_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0080_7) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0080 : ChartReplay 64 83 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative277d80n64 (by decide) (277/197:ℚ) 3329810925804184402712430906155014053810406870793828659806490925210435855122981368276821026311507819435086751740174947636228313753074712450459452307677748491167335343121472229506010114524791321499707321124078773899586961811265391283873144807284035854244224662391587629674965293061453696489481629279476888476805104373221570424714281640489514458606295959379844288328839366558491108984087773584244139420583815571274073627693192292657798976200016983663047260771204852680232108033045400305807314996546450122693027845001413645698123153707680014470459943727557700492776826638310487700089477686547893671714168225553746037678562547847194759163818342055441012991284763862898578997512277673702145614201609336022630450215445550607906828712382018910174678221919963579548252204214852171970594447234316608229203601487073896985272905628241321375766872214010113018373000073789176706450032404471113827279228449077878213238690288946176208785899947522448368830111910839874108470306587951411449298863131746792418871774830053738287666248090109474139536708295279871639581886112582670938346634770259775894406376802112885546471932569399577180655973999522645624642728714870798071752049449227140499604831680662189203979890885288011208372042044817819027022813998566086271146961457034249194904015724306188160912951922607041491838711459886331553797500853132353209036412167160373919740134856680335239861997175733531701100546404940364039150861691990116790439771894334686950750625016528511161369670188544752743032335119692983064029186986219893952971501435276929573125248156556384477587309269308409778351272405079683835678514952037722300341791780155150740862442163413726959116189208268767177944609005658666000191242677164479412200111518088728152587242625190257960253457913514919800361146788065914225971660388584008648992580046678399959894089425481395460495176344586802727420884241571223371525377852423269816767873824446059188901332893714697059891689224264149066494369899689763342256915866127175388495720042421955736708767419049626796779636636076498997496811990273024733056332564585045376473188694638941655223961739112356679877524916202119896496197200187857330107897050985323217089779 j.val
  caps := ![cap_relativeHlawka330Band3Box0080_0,cap_relativeHlawka330Band3Box0080_1,cap_relativeHlawka330Band3Box0080_2,cap_relativeHlawka330Band3Box0080_3,cap_relativeHlawka330Band3Box0080_4,cap_relativeHlawka330Band3Box0080_5,cap_relativeHlawka330Band3Box0080_6,cap_relativeHlawka330Band3Box0080_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0080_0 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929238361032981464834008900911527140578900212555938614235856725694277625450409448186843582981646666679167550994763247475709685666883032288780612032815312209748123089235130060461579998565729733132293659464938851986748455614517983206731520534896769 (-1414239935318259/312500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_1 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929165820329091934479791247659630618871637368689830686292024782237309398572032169313412034821194027014945744630549399980644541407545941083875488742722076290477378637739906552939046357578826828196741860519463686871258089747672478694177884598915201 (-1131371054073200289/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_2 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929095623849027223870272311921323852319692522265392352341801463718448926801612098113320389519764241066965209194978756166572978553093309985438217265420451881428757317672708792770344109436811475855626949385492487728308688046461415814152492279570561 (-1131350861967071007/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_3 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929161053740649795183087591479633229272332164885051208625328751200158935086831975383357996374774160831321969685823338354203687037979145908348601437163311310138823035649305553066997852054887381017510859763685650689155364800289095440358717040849025 (-1131369696246993/250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_4 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929013237405077534985863757017269029703385528255246800821383107858190016210795746808751017590767661240647566152086954438961851169742739064102220316706020875028920036581734337796323918192791137136589558705555201777040620655972183342596603739336833 (-282831780468019617/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_5 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3918568522110049543705064497871027806615369789655330023941895231944310260140317596869864598433238213430012516053809394742551752621834401591346710337021985737080662443445089576512705419934572683666364372954923407661164931324996785828818752835162241 (-9026557293529221/2000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_6 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3928929001628999387167008355201355202127736020910779621217466792843353554315169217701567092210030760676177714748139738010868940099909530847866779005693821679652755001197862031189700401268046737906489877171695268944610093347277820398007739361468547 (-2262605724723237/500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_7 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929015295112656239035530790501905529176673598599722450286344447404560835511561493936076735988858646159339893735310850475831166122639674839490297499070432475930119568943981130346338502459358252016582378594069818313677482488814190989787535078973571 (-17676995367806301/3906250000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_8 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929586712693236147703238934399866666653948957646901451551428986037816517619221411562987932034809068782636242061480585993829434553158513050832562331611999624247885323780563178287141860686299001279917268486988463700899514491099272298608788117618950 (-1131492258298965897/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_9 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929611613559633800404977883468001036486727436768149826634973987664302240780374722022751574932017417392283259228047987082749326648921200253275033203964436975814361947825320284198265787464624377657070514667936809010321598597664792449933711699312902 (-1131499412629697589/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_10 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3929606873018123075088453960212575098670683232153788693338569611823868626470001153364988807234823745647554519798071764151793539182204353929140936926484985092727285507841948163836515072002776042487128120306315057855560347554752525259149010382594179 (-11314980538796241/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_11 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3930485748576694704449180539490786674025842044439390530741242824764917617010478815301226501018623804167203276789836193655176553680099228173485356554567382602403844835458259000307758990400736741232745539846189580421913596763432403630507333210046726 (-452700445692215979/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0080_12 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3928522278795524989422449059298484240369666692658150438873080568162398882818100626096539258564998778363819145042928489613368666518322034098688537869530403988152500184025871032866628479485034398659889292883048817644005780414426429785622477800440071 (-2262371512675302753/500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0080 : ChartTree 83 8 :=
  .split 0 false
    (.split 2 true
      (.split 1 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0080_0)
            (.leaf leaf_relativeHlawka330Band3Box0080_1))
          (.leaf leaf_relativeHlawka330Band3Box0080_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0080_3)
          (.leaf leaf_relativeHlawka330Band3Box0080_4)))
      (.leaf leaf_relativeHlawka330Band3Box0080_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0080_6)
            (.leaf leaf_relativeHlawka330Band3Box0080_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0080_8)
            (.leaf leaf_relativeHlawka330Band3Box0080_9)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0080_10)
          (.leaf leaf_relativeHlawka330Band3Box0080_11)))
      (.leaf leaf_relativeHlawka330Band3Box0080_12))

private def supportIndex_relativeHlawka330Band3Box0080 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0080_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0080.support (supportIndex_relativeHlawka330Band3Box0080 0 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0080_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band3Box0080.support (supportIndex_relativeHlawka330Band3Box0080 64 (by decide) j)).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0080 : ∀ j, ((model_relativeHlawka330Band3Box0080.support j).witness).Valid supportGridRelative277d80n64 (277/197:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0080 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0080_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0080 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0080_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0080_0_valid : leaf_relativeHlawka330Band3Box0080_0.Valid model_relativeHlawka330Band3Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0080_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_1_valid : leaf_relativeHlawka330Band3Box0080_1.Valid model_relativeHlawka330Band3Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0080_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_2_valid : leaf_relativeHlawka330Band3Box0080_2.Valid model_relativeHlawka330Band3Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0080_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_3_valid : leaf_relativeHlawka330Band3Box0080_3.Valid model_relativeHlawka330Band3Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0080_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_4_valid : leaf_relativeHlawka330Band3Box0080_4.Valid model_relativeHlawka330Band3Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0080_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_5_valid : leaf_relativeHlawka330Band3Box0080_5.Valid model_relativeHlawka330Band3Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0080_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_6_valid : leaf_relativeHlawka330Band3Box0080_6.Valid model_relativeHlawka330Band3Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0080_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_7_valid : leaf_relativeHlawka330Band3Box0080_7.Valid model_relativeHlawka330Band3Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0080_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_8_valid : leaf_relativeHlawka330Band3Box0080_8.Valid model_relativeHlawka330Band3Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0080_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_9_valid : leaf_relativeHlawka330Band3Box0080_9.Valid model_relativeHlawka330Band3Box0080 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0080_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_10_valid : leaf_relativeHlawka330Band3Box0080_10.Valid model_relativeHlawka330Band3Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0080_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_11_valid : leaf_relativeHlawka330Band3Box0080_11.Valid model_relativeHlawka330Band3Box0080 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0080_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0080_12_valid : leaf_relativeHlawka330Band3Box0080_12.Valid model_relativeHlawka330Band3Box0080 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0080) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0080_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0080 : tree_relativeHlawka330Band3Box0080.Valid model_relativeHlawka330Band3Box0080 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0080_0_valid,leaf_relativeHlawka330Band3Box0080_1_valid⟩,leaf_relativeHlawka330Band3Box0080_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0080_3_valid,leaf_relativeHlawka330Band3Box0080_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0080_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0080_6_valid,leaf_relativeHlawka330Band3Box0080_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0080_8_valid,leaf_relativeHlawka330Band3Box0080_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0080_10_valid,leaf_relativeHlawka330Band3Box0080_11_valid⟩⟩,leaf_relativeHlawka330Band3Box0080_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0080 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(277/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0080.orders model_relativeHlawka330Band3Box0080.signs := by
    simpa only [model_relativeHlawka330Band3Box0080,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0080.orders model_relativeHlawka330Band3Box0080.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0080.orders model_relativeHlawka330Band3Box0080.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0080.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0080_0_valid
    · exact cap_relativeHlawka330Band3Box0080_1_valid
    · exact cap_relativeHlawka330Band3Box0080_2_valid
    · exact cap_relativeHlawka330Band3Box0080_3_valid
    · exact cap_relativeHlawka330Band3Box0080_4_valid
    · exact cap_relativeHlawka330Band3Box0080_5_valid
    · exact cap_relativeHlawka330Band3Box0080_6_valid
    · exact cap_relativeHlawka330Band3Box0080_7_valid
  have hExtra : model_relativeHlawka330Band3Box0080.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0080.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0080,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0080.signs i (model_relativeHlawka330Band3Box0080.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0080 p (69/20 : ℝ) (277/80:ℚ) (277/197:ℚ) supportGridRelative277d80n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative277d80n64,support_relativeHlawka330Band3Box0080,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0080 valid_relativeHlawka330Band3Box0080
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(277/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0080 p ha hb X h he ht

#print axioms solution
