-- Prove2me | solution 1 for Hlawka320.b0r130c0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:51:55.721819+00:00
-- url     : https://prove2.me/submissions/8f0b5cbf-8e5f-4696-9129-2211169e4b10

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

def gridExponentsRelative1033d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113386266012, 10113386266015), (10227167707764, 10227167707767), (10341342646805, 10341342646808),
  (10455909424594, 10455909424597), (10570866402114, 10570866402117), (10686211959498, 10686211959501), (10801944495662, 10801944495665),
  (10918062427950, 10918062427953), (11034564191787, 11034564191790), (11151448240345, 11151448240348), (11268713044210, 11268713044213),
  (11386357091064, 11386357091067), (11504378885373, 11504378885376), (11622776948083, 11622776948086), (11741549816323, 11741549816326),
  (11860696043114, 11860696043117), (11980214197092, 11980214197095), (12100102862227, 12100102862230), (12220360637558, 12220360637561),
  (12340986136931, 12340986136934), (12461977988743, 12461977988746), (12583334835691, 12583334835694), (12705055334529, 12705055334532),
  (12827138155834, 12827138155837), (12949581983768, 12949581983771), (13072385515852, 13072385515855), (13195547462749, 13195547462752),
  (13319066548044, 13319066548047), (13442941508030, 13442941508033), (13567171091506, 13567171091509), (13691754059572, 13691754059575),
  (13816689185432, 13816689185435), (13941975254202, 13941975254205), (14067611062716, 14067611062719), (14193595419349, 14193595419352),
  (14319927143830, 14319927143833), (14446605067067, 14446605067070), (14573628030974, 14573628030977), (14700994888302, 14700994888305),
  (14828704502473, 14828704502476), (14956755747417, 14956755747420), (15085147507415, 15085147507418), (15213878676940, 15213878676943),
  (15342948160509, 15342948160512), (15472354872531, 15472354872534), (15602097737162, 15602097737165), (15732175688160, 15732175688163),
  (15862587668748, 15862587668751), (15993332631475, 15993332631478), (16124409538082, 16124409538085), (16255817359367, 16255817359370),
  (16387555075062, 16387555075065), (16519621673698, 16519621673701), (16652016152490, 16652016152493), (16784737517208, 16784737517211),
  (16917784782059, 16917784782062), (17051156969573, 17051156969576), (17184853110485, 17184853110488), (17318872243624, 17318872243627),
  (17453213415801, 17453213415804), (17587875681701, 17587875681704), (17722858103779, 17722858103782), (17858159752150, 17858159752153),
  (17993779704492, 17993779704495), (18129717045945, 18129717045948), (18265970869007, 18265970869010), (18402540273443, 18402540273446),
  (18539424366188, 18539424366191), (18676622261252, 18676622261255), (18814133079630, 18814133079633), (18951955949210, 18951955949213),
  (19090090004687, 19090090004690), (19228534387475, 19228534387478), (19367288245622, 19367288245625), (19506350733724, 19506350733727),
  (19645721012845, 19645721012848), (19785398250436, 19785398250439), (19925381620254, 19925381620257), (20065670302285, 20065670302288),
  (20206263482665, 20206263482668), (20347160353609, 20347160353612), (20488360113332, 20488360113335), (20629861965977, 20629861965980),
  (20771665121547, 20771665121550), (20913768795829, 20913768795832), (21056172210328, 21056172210331), (21198874592199, 21198874592202),
  (21341875174177, 21341875174180), (21485173194514, 21485173194517), (21628767896913, 21628767896916), (21772658530463, 21772658530466),
  (21916844349579, 21916844349582), (22061324613938, 22061324613941), (22206098588416, 22206098588419), (22351165543035, 22351165543038),
  (22496524752898, 22496524752901), (22642175498131, 22642175498134), (22788117063832, 22788117063835), (22934348740006, 22934348740009),
  (23080869821520, 23080869821523), (23227679608039, 23227679608042), (23374777403977, 23374777403980), (23522162518447, 23522162518450),
  (23669834265202, 23669834265205), (23817791962589, 23817791962592), (23966034933500, 23966034933503), (24114562505317, 24114562505320),
  (24263374009868, 24263374009871), (24412468783374, 24412468783377), (24561846166409, 24561846166412), (24711505503846, 24711505503849),
  (24861446144814, 24861446144817), (25011667442655, 25011667442658), (25162168754875, 25162168754878), (25312949443103, 25312949443106),
  (25464008873046, 25464008873049), (25615346414449, 25615346414452), (25766961441049, 25766961441052), (25918853330537, 25918853330540),
  (26071021464516, 26071021464519), (26223465228459, 26223465228462), (26376184011672, 26376184011675), (26529177207253, 26529177207256),
  (26682444212055, 26682444212058), (26835984426645, 26835984426648), (26989797255272, 26989797255275), (27143882105823, 27143882105826),
  (27298238389792, 27298238389795)
]

def supportGridRelative1033d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1033d320n128[i.val]!⟩

theorem supportGridValidRelative1033d320n128 : supportGridRelative1033d320n128.Valid (1033/713:ℚ) (1033/713:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (413/128 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2396452826317/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (331981821963/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12396452826317/10000000000000 : ℝ) ^ (413/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12396452826317/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(413/128:ℚ)) ⟨12396452826317, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3514090484033/2500000000000 : ℝ) ^ (413/128 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3514090484033/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(413/128:ℚ)) ⟨3514090484033, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (413/128 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(24207613/20650000:ℚ),(59077707/25812500:ℚ),(709413/1000000:ℚ),(2396452826317/10000000000000:ℚ),(331981821963/2000000000000:ℚ)⟩
private def cap_relativeHlawka320b0r130CompactBranch00_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32297/50000000:ℚ),(151099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch00_0_valid : cap_relativeHlawka320b0r130CompactBranch00_0.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch00_0) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch00_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(151099/50000000:ℚ),(151099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch00_1_valid : cap_relativeHlawka320b0r130CompactBranch00_1.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch00_1) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch00_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999702996159/1000000000000:ℚ),(539801/100000000:ℚ),(30217/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch00_2_valid : cap_relativeHlawka320b0r130CompactBranch00_2.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch00_2) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch00_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9997029957331/10000000000000:ℚ),(539801/100000000:ℚ),(16147/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch00_3_valid : cap_relativeHlawka320b0r130CompactBranch00_3.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch00_3) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch00_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994060475883/10000000000000:ℚ),(539753/100000000:ℚ),(539753/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch00_4_valid : cap_relativeHlawka320b0r130CompactBranch00_4.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch00_4) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r130CompactBranch00 : ChartReplay 128 36 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 55297553589580527466518845099081078021283617595727103216200919543240475000096176904094696271300129775949682408224634846450410335936595121181761837750792722442471385971070702793004770952766079037517607264654550929214561188154436569103697041295639579567821232185987869731734335781720079055809141189674547541546631245122983690143831192430603329554300659061734166695058821984597670727547513062912658456352839842145891881449668018149040664762615126276006333945343090718770277163778507327099166041849311551352668321194248494064218552105628211771809121864679113205077471666281339372178766247231863887703069704501556643099386543050965604102605363387786832502195047960614171860019858232100265844462148671226188361442082438777372942231070469721902495149846908365573713380419909895735057982052490181712927052453623300789747108887232784702900990014067996133764131279488849155369945385127999539407281818669720797268550132727019330269072422731564 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch00_0,cap_relativeHlawka320b0r130CompactBranch00_1,cap_relativeHlawka320b0r130CompactBranch00_2,cap_relativeHlawka320b0r130CompactBranch00_3,cap_relativeHlawka320b0r130CompactBranch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch00_0 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3502081241047539995116275333697142604611909501728074918584301771540330703131676701261627195407013445982239583300904070000592453505443955516501052086070543973265264753100973047139759723645098350996054414907825315374160902980027574690448058904649857 (-16658694762713761225443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch00_1 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3502113304820066382630090830182288073459530250705651475682810304899378477172873309908611616072353896192733856797751953845767034215549959730228504891337840280104591564780934946043210186775176472298684009901324561821073497625757526383241236763336962 (-1665884725883849097537/413000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch00_2 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3501998151336442860124324151237105056398970842668767373978239189494582872444215615556097874819513512422046789257817412112155151765691940756593732941633194960937421465803102657188702460527301573374772944069490778731576261856756460371230250993754243 (-16658299401867474132813/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch00_3 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3501921391029670048413037040921714222078349085697666347775886439936855846747485542829825129352508064635815778461939793659060067563673079829233673818966498165151791930994618103925946628000069819787892965613392715663895197953499011762946720601170180 (-16657934049739052230443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch00_4 : ReplayLeaf 36 5 := (decodeReplayLeaf 16 3501977339838271095636860302933652585274527873320916542673197274932901222687078994176031095292903789862362616952809558660295528177552917720065719324612820506007578767981735919848824996878605515490512575668241306406838255703697263751435529438585092 (-4164550055240686965153/1032500000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch00 : ChartTree 36 5 :=
  .split 0 false
    (.leaf leaf_relativeHlawka320b0r130CompactBranch00_0)
    (.split 2 false
      (.leaf leaf_relativeHlawka320b0r130CompactBranch00_1)
      (.split 0 true
        (.leaf leaf_relativeHlawka320b0r130CompactBranch00_2)
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0r130CompactBranch00_3)
          (.leaf leaf_relativeHlawka320b0r130CompactBranch00_4))))

private theorem support_relativeHlawka320b0r130CompactBranch00 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch00.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r130CompactBranch00_0_valid : leaf_relativeHlawka320b0r130CompactBranch00_0.Valid model_relativeHlawka320b0r130CompactBranch00 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch00) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320b0r130CompactBranch00_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch00_1_valid : leaf_relativeHlawka320b0r130CompactBranch00_1.Valid model_relativeHlawka320b0r130CompactBranch00 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch00) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320b0r130CompactBranch00_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch00_2_valid : leaf_relativeHlawka320b0r130CompactBranch00_2.Valid model_relativeHlawka320b0r130CompactBranch00 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch00) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch00_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch00_3_valid : leaf_relativeHlawka320b0r130CompactBranch00_3.Valid model_relativeHlawka320b0r130CompactBranch00 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch00) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320b0r130CompactBranch00_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch00_4_valid : leaf_relativeHlawka320b0r130CompactBranch00_4.Valid model_relativeHlawka320b0r130CompactBranch00 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch00) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320b0r130CompactBranch00_4 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch00 : tree_relativeHlawka320b0r130CompactBranch00.Valid model_relativeHlawka320b0r130CompactBranch00 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false) := by
  exact ⟨leaf_relativeHlawka320b0r130CompactBranch00_0_valid,⟨leaf_relativeHlawka320b0r130CompactBranch00_1_valid,⟨leaf_relativeHlawka320b0r130CompactBranch00_2_valid,⟨leaf_relativeHlawka320b0r130CompactBranch00_3_valid,leaf_relativeHlawka320b0r130CompactBranch00_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch00 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch00.orders model_relativeHlawka320b0r130CompactBranch00.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch00,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch00.orders model_relativeHlawka320b0r130CompactBranch00.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch00.orders model_relativeHlawka320b0r130CompactBranch00.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch00.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch00_0_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_1_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_2_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_3_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_4_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch00.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch00.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch00,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch00.signs i (model_relativeHlawka320b0r130CompactBranch00.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch00 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch00,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch00] using hRegion) tree_relativeHlawka320b0r130CompactBranch00 valid_relativeHlawka320b0r130CompactBranch00
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def model_relativeHlawka320b0r130CompactBranch10 : ChartReplay 128 30 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 256434522345014231842857097241212558863871207325678661767116307461172990358717282699735270420639661412726646973887778954021364044818250929683483458223183289619626959114872511319418755866496012164727499461436842184386111132439060123731461777299875784432590180883126903070874764882034245055062946382888796912855069655731004526009031636957937269935557846324376509815221297485720974169692674928548839350767575153118590955590717986296252383048533665747657502221877155475414577347271372803253767878889069681423507983706686327419505310015986628869673498726198512728515328201323085193971085729306726724481027913177154032500585711014525946834223954861303414185290088781697251827137687059217333319843129642890363573888008740192089074744005993529070590254367229348644997415466340835345021 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch00_0,cap_relativeHlawka320b0r130CompactBranch00_2,cap_relativeHlawka320b0r130CompactBranch00_3,cap_relativeHlawka320b0r130CompactBranch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch10_0 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3502115883466273294207411189764482642531438142076352038151931238120315784447044171372221344554437244329023405110954016457275490589069966763670476314653480437151501844482701189177383508834687276480807190559051836772175718995099930833293893243900033 (-16658859529105809122187/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch10_1 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3502027115524135281533003191044013996626193593841225929864913173430975441436508095298492581612893501104867837422477066127630280476922502159475134001048059625045641848266790214197048773117267259666613044149255419693366941926585338150798628427575427 (-16658437104682014243003/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch10_2 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3501928788358181981733775600404125123296305876507664258157065839251869948777245048480563300399060524821904815966509296162345972508417177719003076127512715045161491179083597427588884592054316035193377877826014469270972253936861645560404585564561667 (-4164492332364651287769/1032500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch10_3 : ReplayLeaf 30 4 := (decodeReplayLeaf 16 3501976688664987126486411192208979142754324124983659917232231737685925199399358237403663943485077405028073493679529099007008634558392160735020835354114896958156392693227816831211812106262950777853606885641218454846265641339303348954369428828938499 (-4164549305389381539903/1032500000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch10 : ChartTree 30 4 :=
  .split 0 false
    (.leaf leaf_relativeHlawka320b0r130CompactBranch10_0)
    (.split 0 true
      (.leaf leaf_relativeHlawka320b0r130CompactBranch10_1)
      (.split 1 true
        (.leaf leaf_relativeHlawka320b0r130CompactBranch10_2)
        (.leaf leaf_relativeHlawka320b0r130CompactBranch10_3)))

private theorem support_relativeHlawka320b0r130CompactBranch10 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch10.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r130CompactBranch10_0_valid : leaf_relativeHlawka320b0r130CompactBranch10_0.Valid model_relativeHlawka320b0r130CompactBranch10 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch10) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false false) leaf_relativeHlawka320b0r130CompactBranch10_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch10_1_valid : leaf_relativeHlawka320b0r130CompactBranch10_1.Valid model_relativeHlawka320b0r130CompactBranch10 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch10) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch10_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch10_2_valid : leaf_relativeHlawka320b0r130CompactBranch10_2.Valid model_relativeHlawka320b0r130CompactBranch10 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch10) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320b0r130CompactBranch10_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch10_3_valid : leaf_relativeHlawka320b0r130CompactBranch10_3.Valid model_relativeHlawka320b0r130CompactBranch10 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch10) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320b0r130CompactBranch10_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch10 : tree_relativeHlawka320b0r130CompactBranch10.Valid model_relativeHlawka320b0r130CompactBranch10 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) := by
  exact ⟨leaf_relativeHlawka320b0r130CompactBranch10_0_valid,⟨leaf_relativeHlawka320b0r130CompactBranch10_1_valid,⟨leaf_relativeHlawka320b0r130CompactBranch10_2_valid,leaf_relativeHlawka320b0r130CompactBranch10_3_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch10 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch10.orders model_relativeHlawka320b0r130CompactBranch10.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch10.orders model_relativeHlawka320b0r130CompactBranch10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch10.orders model_relativeHlawka320b0r130CompactBranch10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch10.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch00_0_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_2_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_3_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_4_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch10.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch10.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch10,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch10.signs i (model_relativeHlawka320b0r130CompactBranch10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch10 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch10] using hRegion) tree_relativeHlawka320b0r130CompactBranch10 valid_relativeHlawka320b0r130CompactBranch10
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def model_relativeHlawka320b0r130CompactBranch20 : ChartReplay 128 35 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 702230253738856059456993694380029174035257424437626461970971381967705835152754349438212370314565995085883971588883140547439820687632996858014346579785676396841648174068018738921847346697216051287331666798554579643706347959964853311776695621922624617644339713961225663772849781549529379512020648134564913559201174633775402260112391844895900555218294603692846626954431881196722690183380431500007363258116447189203167137576475615977661075490724868689102992806936873204676727896000668159813964742744982057858805969427204198554210107174002694863449192292511753934713238139863378593060188932869211687718105790096093407584224936669034357478229863612096501024355309191035147224792458662310304405498197952431279608034831111566202432160922063960179241703378201844600802195823326160440661593946979885579470422810461279688468871697374783246090847588065401216810705885915778662125140491326670019609973972039056164362232 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch00_0,cap_relativeHlawka320b0r130CompactBranch00_3,cap_relativeHlawka320b0r130CompactBranch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch20_0 : ReplayLeaf 35 3 := (decodeReplayLeaf 16 3502126745036657806693484094920557863916758817234893880783851734266118744803965929404529356044277104382913838782757571619030924550933989859984469704352462444574853394988984270624395951454687464670931263910146410802031597611123585237537284471251073 (-1665891128303490564981/413000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch20_1 : ReplayLeaf 35 3 := (decodeReplayLeaf 16 3502129167401276196036576505975635615568209250846537476933574343037590136190446027058022603388499603672594162832876156369158950507936340178232874738315807281161109637040252267464318734368576677458069629162937364826628450220518969228485319796744321 (-3331784509115484186249/826000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch20_2 : ReplayLeaf 35 3 := (decodeReplayLeaf 16 3502133986083581037905913265445109844252646812477343617176590569605463506373432665019294787184325034250867285636892182100770670279301503302904202219908548470188014013333645763937776173834964568747980420832637999819973805927293078087021452278927489 (-8329472901434928037401/2065000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch20_3 : ReplayLeaf 35 3 := (decodeReplayLeaf 16 3502122994278539214726914868760503474836791339814871995238273071994711376048506487877717247861182519719204633354851030852165485388742236015030147392813825078169612820678236212522122476110496166171308746155343748877233152920986984031938076336435329 (-16658893212673574654781/4130000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch20 : ChartTree 35 3 :=
  .split 2 true
    (.split 1 true
      (.leaf leaf_relativeHlawka320b0r130CompactBranch20_0)
      (.leaf leaf_relativeHlawka320b0r130CompactBranch20_1))
    (.split 1 true
      (.leaf leaf_relativeHlawka320b0r130CompactBranch20_2)
      (.leaf leaf_relativeHlawka320b0r130CompactBranch20_3))

private theorem support_relativeHlawka320b0r130CompactBranch20 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch20.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r130CompactBranch20_0_valid : leaf_relativeHlawka320b0r130CompactBranch20_0.Valid model_relativeHlawka320b0r130CompactBranch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320b0r130CompactBranch20_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch20_1_valid : leaf_relativeHlawka320b0r130CompactBranch20_1.Valid model_relativeHlawka320b0r130CompactBranch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320b0r130CompactBranch20_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch20_2_valid : leaf_relativeHlawka320b0r130CompactBranch20_2.Valid model_relativeHlawka320b0r130CompactBranch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320b0r130CompactBranch20_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch20_3_valid : leaf_relativeHlawka320b0r130CompactBranch20_3.Valid model_relativeHlawka320b0r130CompactBranch20 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch20) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320b0r130CompactBranch20_3 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch20 : tree_relativeHlawka320b0r130CompactBranch20.Valid model_relativeHlawka320b0r130CompactBranch20 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) := by
  exact ⟨⟨leaf_relativeHlawka320b0r130CompactBranch20_0_valid,leaf_relativeHlawka320b0r130CompactBranch20_1_valid⟩,⟨leaf_relativeHlawka320b0r130CompactBranch20_2_valid,leaf_relativeHlawka320b0r130CompactBranch20_3_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch20 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch20.orders model_relativeHlawka320b0r130CompactBranch20.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch20.orders model_relativeHlawka320b0r130CompactBranch20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch20.orders model_relativeHlawka320b0r130CompactBranch20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch20.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch00_0_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_3_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_4_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch20.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch20.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch20,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch20.signs i (model_relativeHlawka320b0r130CompactBranch20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch20 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch20] using hRegion) tree_relativeHlawka320b0r130CompactBranch20 valid_relativeHlawka320b0r130CompactBranch20
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r130CompactBranch30_1 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9997029957331/10000000000000:ℚ),(539801/100000000:ℚ),(13801/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_1_valid : cap_relativeHlawka320b0r130CompactBranch30_1.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_1) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(34792011/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9996712569633/10000000000000:ℚ),(134949/25000000:ℚ),(923/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_2_valid : cap_relativeHlawka320b0r130CompactBranch30_2.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_2) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_3 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9997906850883/10000000000000:ℚ),(348711/100000000:ℚ),(923/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_3_valid : cap_relativeHlawka320b0r130CompactBranch30_3.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_3) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(1204872467/2500000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(1204872467/2500000000000:ℚ),(651330811/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_4 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9994324093479/10000000000000:ℚ),(730881/100000000:ℚ),(115347/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_4_valid : cap_relativeHlawka320b0r130CompactBranch30_4.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_4) (p:=(413/128:ℚ)) (caps:=![⟨(1204872467/2500000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(1204872467/2500000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(34792011/2500000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_5 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9995254663383/10000000000000:ℚ),(539753/100000000:ℚ),(348683/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_5_valid : cap_relativeHlawka320b0r130CompactBranch30_5.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_5) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(1204872467/2500000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1204872467/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9991672918463/10000000000000:ℚ),(269811/50000000:ℚ),(730823/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_6_valid : cap_relativeHlawka320b0r130CompactBranch30_6.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_6) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(1204872467/2500000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1204872467/2500000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_7 : RectangleCap := ⟨⟨(1/16:ℚ),(3/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9996448850883/10000000000000:ℚ),(348683/100000000:ℚ),(348683/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_7_valid : cap_relativeHlawka320b0r130CompactBranch30_7.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_7) (p:=(413/128:ℚ)) (caps:=![⟨(651330811/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(651330811/5000000000000:ℚ),(1204872467/2500000000000:ℚ)⟩,⟨(1204872467/2500000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(1204872467/2500000000000:ℚ),(1204872467/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch30_8 : RectangleCap := ⟨⟨(3/32:ℚ),(1/8:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(624554176167/625000000000:ℚ),(730823/100000000:ℚ),(174299/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch30_8_valid : cap_relativeHlawka320b0r130CompactBranch30_8.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch30_8) (p:=(413/128:ℚ)) (caps:=![⟨(1204872467/2500000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(1204872467/2500000000000:ℚ),(1204872467/2500000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(651330811/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(1204872467/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r130CompactBranch30 : ChartReplay 128 132 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 1091762663030936823122986411333552060977385055039139258953972572618583262532712017329041221475466371949341913405948270891350119917398392797447690468652772867081498376821383713636038624443193169693391859745595118557897380993405419906778420265051250352476000217085832543595657926637601430194948714510588089242860081338126909139814522690042553425374784685424756203594503779271863998325316162600419376675419219358884090361301654156439441097937441397393745679660799798772326905537875059499774443089535118803745234043566423872326256688519611762022562835962742359705713681686894778258049826767245630264678086072249308386719107679638583903148380836533777114005333324865057603910928706603778753170844016007316563108552523956403097877002140195294338589621325173830464553224498508734410305923510978678979327141415955062599198936818751039437457848684091435978635910324788338806149162391428176189797093023039555027457822800218016520940777834324940223811042529801770049133457266581771544829632107788345702785606866501133546740290284829660702671063496441556937551261638580718692979646848244818173626793486181281815097211147791770758551675026332012620252275504443186025005845670540815772093866070299657619951002504734913228874459651351339380080791303709422095654974445647740479480841462003644028458411119860940685361259666396571871855403638488335943182232906077496199462673207606217781235517404216167726085281344185485910888083579171334826009564326855114275468324130910793545638914018680278313878595454255832383398306627814128885416570034321222504630344730849545450302310889780861905043511751222470449552379675457433773778527492636598471634186224352554089502191230933062535970451810427806498219501610484745899699047638370152427672071630373771247981064159821266891531174154320728584820456593585889677896985625416564826133930909180726973418053170421688051889373754567418085077585261444852620398540099867094297452624982102683414284859511995702551114651346615762928616102649162688071000809696777871444271199668079158422067430763360988382283182726801024090759569439901624641090037839652918810064436537115532206430735121775315471825519325524983542535139199014119499031831673642117058950203952233302646543186188319404582530363331231010235991896169020573503931904389741287631889651909698876374359784599934527982495858083327048791969886531907689204304862159566360454264348564954692101551355332630839790000778133129444888106488730460390062587695423803216392247988946656031126201618808673363572204051532930796338924460141126365839839854731989938278556769836257568501751443954256132389507933660263373047025618423549252152534459285306148353646047524850435315700288459270319600028680900831058091367916082873321455619099663043093809089562216131070731546487898673476695474290692891351436516850020561260900259288160886024822587874692620769412641359556260789620018570821186864717116895972503510623280599716678100201024751097790391724431553874382980759169967976913869864507542485653059647568633580295141050646382916030688354220111807631820124833246400216639132774031550561629313904230774110200641060546185178737407819077693016712067073925016142931248307666089331716888640449079900937414575614408838722219659779868607698800630840909141810795360243433912951576620147206580725121680169726518313285693634124106720727328792541363674854220323942520613425674376104543982244938690477317588994472661419952338861746077881760541342761058882156405489635881322129521 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch00_3,cap_relativeHlawka320b0r130CompactBranch30_1,cap_relativeHlawka320b0r130CompactBranch30_2,cap_relativeHlawka320b0r130CompactBranch30_3,cap_relativeHlawka320b0r130CompactBranch30_4,cap_relativeHlawka320b0r130CompactBranch30_5,cap_relativeHlawka320b0r130CompactBranch30_6,cap_relativeHlawka320b0r130CompactBranch30_7,cap_relativeHlawka320b0r130CompactBranch30_8,cap_relativeHlawka320b0r130CompactBranch00_4]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch30_0 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500730759749430749722132953171225333802108910492938008223568818782806449615347236559386799503713500392805300545345476662792190352860137042965516334681295189199864860170887456815428456013999332699438501537245686931116491351795792878452220262572288 (-8326135435773966239133/2065000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_1 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500558537439156266334058328366106539580607331289078013088633588371027337044746650854394011603664222217605905521677768374970116052782084180507611994695796630728426288521516843454857394420685332944074148062097513960468823321723106871383544453800064 (-16651451737337871352419/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_2 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500817834641028349761189926908684499176158974815238011746644661563147854141156984752676564306104713060678623534711235482669506856578210037780182081020532346299910878634143389166968367417025678295316695032180667351466064548144292860495491277570179 (-16652685027907781023419/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_3 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502142789946387168516479159359556120838575499246314747880000682358519852915681826481807081292536651029847123386704271278684523814304590301620361216353638055830811042856337298456026166041411598790403167396787682615126622646784226452129476112101507 (-4164746878091672007897/1032500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_4 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3501886774657868762181469247699789208098729972999509999918517031303376689328601246941304727116116816832756595964259960946402142707321914941303034553653437571263141218301937783492113210430984684153118128538024228652700933075275536626858478084128896 (-3331553908995352997007/826000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_5 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500954867547010754907270150813420844485728243024732485721994349403976966873990019345570258172789390565854140038098273190497276441766364668720506069611437908782981248283564835479395602550222887598562523607209910434457738536876346523855150559178880 (-16653336817431039342669/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_6 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500753628955181112010678056425710236637245479059003806996926815362341180168843843461001312479059210994732266867222763460155116727911668148765727597242316907474231427590298524413345601930377078722232987104476074320150016119729973668489961642819715 (-4163094852108540472263/1032500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_7 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502095514765935033539631292026948688452010362419233471430448088118669176247216520650925035220659375300121124795787729199270877551998645285739999710273924030949520216272482548055453292471660383366331106182659933214576971657711667289605064207335555 (-16658762381426751525831/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_8 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502082413159452049185789206539085444616991424833215675909792468802357067323576103367589807094712910367883341137582491733423522329555741443874081914252687488810419758610132515181311747087462649575878835775881477614330439886285356278691858842214531 (-16658700038347163725197/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_9 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500807363774614241940300357197041587143681947898922159105769736008899323311113872273883581731610386930757464242386792783878018270178442668943203137313090217646691652943164283425642752401660030975624591586297990816891070825652889432762482866475139 (-16652635329754417980633/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_10 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3501406833900289013005235234016093934417066941595538108069080875396888761781045464018916670190927947385606450554301211102279949398059599191440313901704308286750881293532213090899720708684081353465313664394434799497481296003692322130611983046107392 (-16655486790123641433669/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_11 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500818407673518840408208154362907458142434450074697894901394467946817609625496900963282962797844411668702447647713861472006511941198442046978074365210196860838319026845359770004787219504882561866616825214293680658149045267289024208353285525819523 (-16652687729362995880419/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_12 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502169644332637968518176309608072368454599348730989114311805093443503772459688738531502151112075328678213948088803417473992574260826567071352839458607918004635553724342053926385440358181552893582659164042891011190969922068166779266319592577765507 (-16659115196584421201007/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_13 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502155214332654447628475237572786684816174591061514279236849191044837123221932541565224155121001732662993473159123682621861927731326736997702822217529072804364826126914219413296030039639446426773908012146877629259383072831736827175971205845168259 (-16659046700524955460723/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_14 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3501362528070014961959694442774297368670158270234985117795735930617049788982996263561050484259003670525268238738951877941877877384373603515035371788440582946288071392339923194014985597098126581757675784819147254622002795281314803761003111255777411 (-16655275820680262136633/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_15 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500724117781929075676696097303770796953155853681646159279312293286993941011307637901303902268083425603454555299806338681327952843761635476769025494021674706099058614613659929951463344518339529877586704605792544645735678873774132211961355089965187 (-8326119604493205489/2065000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_16 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502118175596234539764906713965895230489191035497755887973143705677301743135229931502549464591772792609134473973869540239465376143363385185855261816685549151163520398338215479026273892957909442925952789192260520171064875978460916175768920595976323 (-16658870256150844276257/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_17 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3502097259910337911065662876009985881521752439441082689685985232488881695139631832291333055647837152015851583225189058168567118785498560591134440990604583898549186269848707348578880601513727994811188025354518370248067920983096168035719228590866563 (-520586594356437941163/129062500000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_18 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500254231139862398147190339934273142059491983148726522159658251201139838899243249590481859118419900133657194411460971510298451775383404331117298580576619099661739362852261519300624657070225849442287517334795544877747169054831721886684769601249411 (-16650004118805234758367/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch30_19 : ReplayLeaf 132 10 := (decodeReplayLeaf 16 3500249282222900124126415981792209102656294967838462653761547175181962747343016220533683181811228249553320281985724689981133620755852215369878663697983125448769198111101558951620578060392378978389990861342792500911842160604959845195578652666691715 (-16649980394212877342109/4130000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch30 : ChartTree 132 10 :=
  .split 1 true
    (.split 2 true
      (.split 2 true
        (.leaf leaf_relativeHlawka320b0r130CompactBranch30_0)
        (.split 1 true
          (.leaf leaf_relativeHlawka320b0r130CompactBranch30_1)
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r130CompactBranch30_2)
            (.split 0 false
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_3)
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_4)))))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_relativeHlawka320b0r130CompactBranch30_5)
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r130CompactBranch30_6)
            (.split 1 false
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_7)
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_8))))
        (.leaf leaf_relativeHlawka320b0r130CompactBranch30_9)))
    (.split 2 true
      (.split 1 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320b0r130CompactBranch30_10)
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r130CompactBranch30_11)
            (.split 1 false
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_12)
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_13))))
        (.leaf leaf_relativeHlawka320b0r130CompactBranch30_14))
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r130CompactBranch30_15)
            (.split 1 false
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_16)
              (.leaf leaf_relativeHlawka320b0r130CompactBranch30_17)))
          (.leaf leaf_relativeHlawka320b0r130CompactBranch30_18))
        (.leaf leaf_relativeHlawka320b0r130CompactBranch30_19)))

private def supportIndex_relativeHlawka320b0r130CompactBranch30 {n : ℕ} (start : ℕ) (h : start+n≤132)
    (j : Fin n) : Fin 132 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320b0r130CompactBranch30_through48 : ∀ j : Fin 48, ((model_relativeHlawka320b0r130CompactBranch30.support (supportIndex_relativeHlawka320b0r130CompactBranch30 0 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0r130CompactBranch30_through96 : ∀ j : Fin 48, ((model_relativeHlawka320b0r130CompactBranch30.support (supportIndex_relativeHlawka320b0r130CompactBranch30 48 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0r130CompactBranch30_through132 : ∀ j : Fin 36, ((model_relativeHlawka320b0r130CompactBranch30.support (supportIndex_relativeHlawka320b0r130CompactBranch30 96 (by decide) j)).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320b0r130CompactBranch30 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch30.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht48 : j.val<48
  · let a : Fin 48 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0r130CompactBranch30 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320b0r130CompactBranch30_through48 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 48 := ⟨j.val-48,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0r130CompactBranch30 48 (by decide) a=j := by
      apply Fin.ext
      change 48+(j.val-48)=j.val
      omega
    have hValid := support_relativeHlawka320b0r130CompactBranch30_through96 a
    rwa [hEq] at hValid
  by_cases ht132 : j.val<132
  · let a : Fin 36 := ⟨j.val-96,by omega⟩
    have hEq : supportIndex_relativeHlawka320b0r130CompactBranch30 96 (by decide) a=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have hValid := support_relativeHlawka320b0r130CompactBranch30_through132 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320b0r130CompactBranch30_0_valid : leaf_relativeHlawka320b0r130CompactBranch30_0.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true false) leaf_relativeHlawka320b0r130CompactBranch30_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_1_valid : leaf_relativeHlawka320b0r130CompactBranch30_1.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320b0r130CompactBranch30_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_2_valid : leaf_relativeHlawka320b0r130CompactBranch30_2.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch30_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_3_valid : leaf_relativeHlawka320b0r130CompactBranch30_3.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka320b0r130CompactBranch30_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_4_valid : leaf_relativeHlawka320b0r130CompactBranch30_4.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 2 true true).bisect 1 true true).bisect 0 true true).bisect 0 false true) leaf_relativeHlawka320b0r130CompactBranch30_4 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_5_valid : leaf_relativeHlawka320b0r130CompactBranch30_5.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka320b0r130CompactBranch30_5 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_6_valid : leaf_relativeHlawka320b0r130CompactBranch30_6.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch30_6 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_7_valid : leaf_relativeHlawka320b0r130CompactBranch30_7.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320b0r130CompactBranch30_7 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_8_valid : leaf_relativeHlawka320b0r130CompactBranch30_8.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320b0r130CompactBranch30_8 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_9_valid : leaf_relativeHlawka320b0r130CompactBranch30_9.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 2 true true) leaf_relativeHlawka320b0r130CompactBranch30_9 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_10_valid : leaf_relativeHlawka320b0r130CompactBranch30_10.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka320b0r130CompactBranch30_10 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_11_valid : leaf_relativeHlawka320b0r130CompactBranch30_11.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch30_11 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_12_valid : leaf_relativeHlawka320b0r130CompactBranch30_12.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320b0r130CompactBranch30_12 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_13_valid : leaf_relativeHlawka320b0r130CompactBranch30_13.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true false).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320b0r130CompactBranch30_13 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_14_valid : leaf_relativeHlawka320b0r130CompactBranch30_14.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320b0r130CompactBranch30_14 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_15_valid : leaf_relativeHlawka320b0r130CompactBranch30_15.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch30_15 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_16_valid : leaf_relativeHlawka320b0r130CompactBranch30_16.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka320b0r130CompactBranch30_16 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_17_valid : leaf_relativeHlawka320b0r130CompactBranch30_17.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320b0r130CompactBranch30_17 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_18_valid : leaf_relativeHlawka320b0r130CompactBranch30_18.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320b0r130CompactBranch30_18 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch30_19_valid : leaf_relativeHlawka320b0r130CompactBranch30_19.Valid model_relativeHlawka320b0r130CompactBranch30 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch30) (R:=(((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320b0r130CompactBranch30_19 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch30 : tree_relativeHlawka320b0r130CompactBranch30.Valid model_relativeHlawka320b0r130CompactBranch30 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) := by
  exact ⟨⟨⟨leaf_relativeHlawka320b0r130CompactBranch30_0_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_1_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_2_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_3_valid,leaf_relativeHlawka320b0r130CompactBranch30_4_valid⟩⟩⟩⟩,⟨⟨leaf_relativeHlawka320b0r130CompactBranch30_5_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_6_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_7_valid,leaf_relativeHlawka320b0r130CompactBranch30_8_valid⟩⟩⟩,leaf_relativeHlawka320b0r130CompactBranch30_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320b0r130CompactBranch30_10_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_11_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_12_valid,leaf_relativeHlawka320b0r130CompactBranch30_13_valid⟩⟩⟩,leaf_relativeHlawka320b0r130CompactBranch30_14_valid⟩,⟨⟨⟨leaf_relativeHlawka320b0r130CompactBranch30_15_valid,⟨leaf_relativeHlawka320b0r130CompactBranch30_16_valid,leaf_relativeHlawka320b0r130CompactBranch30_17_valid⟩⟩,leaf_relativeHlawka320b0r130CompactBranch30_18_valid⟩,leaf_relativeHlawka320b0r130CompactBranch30_19_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch30 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch30.orders model_relativeHlawka320b0r130CompactBranch30.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch30.orders model_relativeHlawka320b0r130CompactBranch30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch30.orders model_relativeHlawka320b0r130CompactBranch30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch30.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch00_3_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_1_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_2_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_3_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_4_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_5_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_6_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_7_valid
    · exact cap_relativeHlawka320b0r130CompactBranch30_8_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_4_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch30.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch30.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch30,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch30.signs i (model_relativeHlawka320b0r130CompactBranch30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch30 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch30] using hRegion) tree_relativeHlawka320b0r130CompactBranch30 valid_relativeHlawka320b0r130CompactBranch30
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r130CompactBranch60_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(37743/12500000:ℚ),(1258297/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch60_0_valid : cap_relativeHlawka320b0r130CompactBranch60_0.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch60_0) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r130CompactBranch60 : ChartReplay 128 8 2 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 324016297474926457215749139101897834370916721075551553497557433569073616958946447803058022204711227935630460370429063628718457309753523217966643651379285708552872973716239267794147517569181739569331691354856 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch60_0,cap_relativeHlawka320b0r130CompactBranch00_1]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch60_0 : ReplayLeaf 8 2 := (decodeReplayLeaf 16 3499402835093895000679288897405244948355735314874197888674124223434199206479520033810049076633352792678493188400590716941150059615530816611672327794676254390818951494027884817991430864577510377075384776374968223863301923590028747613856058530574466 (-16645954320144928775643/4130000000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch60 : ChartTree 8 2 :=
  .leaf leaf_relativeHlawka320b0r130CompactBranch60_0

private theorem support_relativeHlawka320b0r130CompactBranch60 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch60.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r130CompactBranch60_0_valid : leaf_relativeHlawka320b0r130CompactBranch60_0.Valid model_relativeHlawka320b0r130CompactBranch60 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch60) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320b0r130CompactBranch60_0 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch60 : tree_relativeHlawka320b0r130CompactBranch60.Valid model_relativeHlawka320b0r130CompactBranch60 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) := by
  exact leaf_relativeHlawka320b0r130CompactBranch60_0_valid

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch60 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch60.orders model_relativeHlawka320b0r130CompactBranch60.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch60,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch60.orders model_relativeHlawka320b0r130CompactBranch60.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch60.orders model_relativeHlawka320b0r130CompactBranch60.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch60.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch60_0_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_1_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch60.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch60.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch60,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch60.signs i (model_relativeHlawka320b0r130CompactBranch60.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch60 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch60,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch60] using hRegion) tree_relativeHlawka320b0r130CompactBranch60 valid_relativeHlawka320b0r130CompactBranch60
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r130CompactBranch70_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(1258297/50000000:ℚ),(37743/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch70_1_valid : cap_relativeHlawka320b0r130CompactBranch70_1.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch70_1) (p:=(413/128:ℚ)) (caps:=![⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch70_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9983412870567/10000000000000:ℚ),(101823/6250000:ℚ),(37743/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch70_5_valid : cap_relativeHlawka320b0r130CompactBranch70_5.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch70_5) (p:=(413/128:ℚ)) (caps:=![⟨(6096684459/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6096684459/5000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(45112112737/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(45112112737/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch70_7 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9950134376817/10000000000000:ℚ),(3404021/100000000:ℚ),(301261/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch70_7_valid : cap_relativeHlawka320b0r130CompactBranch70_7.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch70_7) (p:=(413/128:ℚ)) (caps:=![⟨(45112112737/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(45112112737/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r130CompactBranch70 : ChartReplay 128 43 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 895312584573074107973972228585737711120591908593350901123689838645467044829249219422618117640084171866831942313969096426401681170298509283249389329712441708279939889023446050110041648776962236180078541247906818477761239611566601367152060806252173697850260408213521768828631942118116802000095077870774758445438399176193298034138797186394744158260648545002618621340036638242581712282116728943188606634255514661579818250190151344647603631707550470426590348779755396692683058451391406020808549966560878199806060486007259747742947894377212309530134272964314592645998856022694745504744955400945586849724866826780887768691149091435342724164640471860357118558742524762200293738170860738078907092956171435073644428596320238987107807364934681479992539891889161401775407115101649354183331725086931368255025499186338284251652128435450361107124869289677281114299329217390034169537286343887249774658065706335444533573442420139411878287668264318304014876711413072786603162034460290173135369288056994534131344383886833226199960933727555577723397994023178017632270150058284818793399336993530648176270313209875584191955975204455037 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch00_1,cap_relativeHlawka320b0r130CompactBranch70_1,cap_relativeHlawka320b0r130CompactBranch00_0,cap_relativeHlawka320b0r130CompactBranch00_2,cap_relativeHlawka320b0r130CompactBranch00_3,cap_relativeHlawka320b0r130CompactBranch70_5,cap_relativeHlawka320b0r130CompactBranch00_4,cap_relativeHlawka320b0r130CompactBranch70_7,cap_relativeHlawka320b0r130CompactBranch60_0]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch70_0 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3500697654099648760429835523276385844146873684990996340289213118324417842303659491991419388196222481077419597676860775840866745256278294814330518306725261497317118190668018498674401083321046058645761498329027913198579494299489165307742864322027776 (-10407570819256079307/2581250000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch70_1 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3501877345668709584646801604663675459520720585561938699823178060631704381543431115834646962112159571341991146714552505483347619046960839641736032954104526346666503683886312656963618643104610849765100522081941986324712190332536713641892345792082049 (-4164431253973762857/1032500000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch70_2 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3501809128755429326365305731163960424534634757594705127911245476122784943275481058952241739937307381842389692785632566226590527247265803889158582615933668902950595899023155789127547897792606075220346105470193122168106861743068526832570111918964867 (-260271878425617706581/64531250000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch70_3 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3502018780506094244543758110352284775901319931444674248731801238584575665864493993148942835057561536636222992355857163516903020681981628819767385879173048520584454553541307277791239550736576452250326368369761306135848184275541333261433847088111878 (-16658397843536766522201/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch70_4 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3498753927892464474830012867050836246475662685456906183032861177160638362149076635146296946563589612065239311439185585583616242512210235744190673346082252688833832013976869081136155120618767267206862379297620340632682207590019150961336641659560195 (-832143373780398109287/206500000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch70_5 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3498055375239825557114411114928690433353306056567876752148028729690452713738500625694865834093393030206719826965511455412960604714829613327794030194443782319447844597012615031506155182622721235180160939424942226809808452964938486067413836637106306 (-83197721865683442009/20650000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch70 : ChartTree 43 9 :=
  .split 0 true
    (.split 2 false
      (.leaf leaf_relativeHlawka320b0r130CompactBranch70_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka320b0r130CompactBranch70_1)
        (.split 1 false
          (.split 0 true
            (.leaf leaf_relativeHlawka320b0r130CompactBranch70_2)
            (.leaf leaf_relativeHlawka320b0r130CompactBranch70_3))
          (.leaf leaf_relativeHlawka320b0r130CompactBranch70_4))))
    (.leaf leaf_relativeHlawka320b0r130CompactBranch70_5)

private theorem support_relativeHlawka320b0r130CompactBranch70 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch70.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r130CompactBranch70_0_valid : leaf_relativeHlawka320b0r130CompactBranch70_0.Valid model_relativeHlawka320b0r130CompactBranch70 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch70) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320b0r130CompactBranch70_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch70_1_valid : leaf_relativeHlawka320b0r130CompactBranch70_1.Valid model_relativeHlawka320b0r130CompactBranch70 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch70) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320b0r130CompactBranch70_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch70_2_valid : leaf_relativeHlawka320b0r130CompactBranch70_2.Valid model_relativeHlawka320b0r130CompactBranch70 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch70) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320b0r130CompactBranch70_2 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch70_3_valid : leaf_relativeHlawka320b0r130CompactBranch70_3.Valid model_relativeHlawka320b0r130CompactBranch70 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch70) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320b0r130CompactBranch70_3 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch70_4_valid : leaf_relativeHlawka320b0r130CompactBranch70_4.Valid model_relativeHlawka320b0r130CompactBranch70 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch70) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320b0r130CompactBranch70_4 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch70_5_valid : leaf_relativeHlawka320b0r130CompactBranch70_5.Valid model_relativeHlawka320b0r130CompactBranch70 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch70) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320b0r130CompactBranch70_5 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch70 : tree_relativeHlawka320b0r130CompactBranch70.Valid model_relativeHlawka320b0r130CompactBranch70 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) := by
  exact ⟨⟨leaf_relativeHlawka320b0r130CompactBranch70_0_valid,⟨leaf_relativeHlawka320b0r130CompactBranch70_1_valid,⟨⟨leaf_relativeHlawka320b0r130CompactBranch70_2_valid,leaf_relativeHlawka320b0r130CompactBranch70_3_valid⟩,leaf_relativeHlawka320b0r130CompactBranch70_4_valid⟩⟩⟩,leaf_relativeHlawka320b0r130CompactBranch70_5_valid⟩

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch70 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch70.orders model_relativeHlawka320b0r130CompactBranch70.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch70,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch70.orders model_relativeHlawka320b0r130CompactBranch70.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch70.orders model_relativeHlawka320b0r130CompactBranch70.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch70.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch00_1_valid
    · exact cap_relativeHlawka320b0r130CompactBranch70_1_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_0_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_2_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_3_valid
    · exact cap_relativeHlawka320b0r130CompactBranch70_5_valid
    · exact cap_relativeHlawka320b0r130CompactBranch00_4_valid
    · exact cap_relativeHlawka320b0r130CompactBranch70_7_valid
    · exact cap_relativeHlawka320b0r130CompactBranch60_0_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch70.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch70.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch70,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch70.signs i (model_relativeHlawka320b0r130CompactBranch70.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch70 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch70,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch70] using hRegion) tree_relativeHlawka320b0r130CompactBranch70 valid_relativeHlawka320b0r130CompactBranch70
end HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.DiagonalCutoff4

private def cap_relativeHlawka320b0r130CompactBranch100_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49861600247/50000000000:ℚ),(704109/50000000:ℚ),(1258297/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch100_1_valid : cap_relativeHlawka320b0r130CompactBranch100_1.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch100_1) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(114134202671/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320b0r130CompactBranch100_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(352349/25000000:ℚ),(151099/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320b0r130CompactBranch100_2_valid : cap_relativeHlawka320b0r130CompactBranch100_2.Valid (413/128 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320b0r130CompactBranch100_2) (p:=(413/128:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(114134202671/10000000000000:ℚ),(6096684459/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320b0r130CompactBranch100 : ChartReplay 128 24 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1033d320n128 (by decide) (1033/713:ℚ) 1215742447793731046354895983276115840867417919980687564515280920275193087230563937515860047459987386134176731264101480882747752460131084484319248741462863089240671836844985245156491301077415715742117473923555875004379143080232705335124769546062057567098239151740707746594948722891102445761934855709759950318917198226961059680482150539830987422460847960746837004519559653325292932506543581402791765970621082017851482642493382016870763629607981400659658135250773716121924401344747169963777885618462353810991806514254945594273962049288190082498023836284847822942597692612562467500533455292152514508269667234426441651900075537 j.val
  caps := ![cap_relativeHlawka320b0r130CompactBranch00_1,cap_relativeHlawka320b0r130CompactBranch100_1,cap_relativeHlawka320b0r130CompactBranch100_2,cap_relativeHlawka320b0r130CompactBranch70_1]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320b0r130CompactBranch100_0 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3500951507492862729663258076780656602155990095034597262581643532254873278414431996517693148123535001332208222898492747681358967852688382787940165622795335415731131740289433104478672763222888661738222923555395557134196058878903299053826554257170688 (-16653320720831658650643/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch100_1 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3500919053016364921701091783999445659112117615607487201036640197707123925219657112415207493480522237225067691931489670307268245612736914684329341560480515923853045900588450947482261230005482771292068284364741790829457657307107034050888876134195459 (-16653166257343149904443/4130000000000000000000:ℚ) true)
private def leaf_relativeHlawka320b0r130CompactBranch100_2 : ReplayLeaf 24 4 := (decodeReplayLeaf 16 3498320402766601065587116333869578482870644623183260261698205895228613133197633888614116389820319889756469970274093937676719106718482678976966767641051432949780974177674467907227548367945703926916823229648226024208405849481928115090856328670429314 (-83204026626985007211/20650000000000000000:ℚ) true)

private def tree_relativeHlawka320b0r130CompactBranch100 : ChartTree 24 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_relativeHlawka320b0r130CompactBranch100_0)
      (.leaf leaf_relativeHlawka320b0r130CompactBranch100_1))
    (.leaf leaf_relativeHlawka320b0r130CompactBranch100_2)

private theorem support_relativeHlawka320b0r130CompactBranch100 : ∀ j, ((model_relativeHlawka320b0r130CompactBranch100.support j).witness).Valid supportGridRelative1033d320n128 (1033/713:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320b0r130CompactBranch100_0_valid : leaf_relativeHlawka320b0r130CompactBranch100_0.Valid model_relativeHlawka320b0r130CompactBranch100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka320b0r130CompactBranch100_0 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch100_1_valid : leaf_relativeHlawka320b0r130CompactBranch100_1.Valid model_relativeHlawka320b0r130CompactBranch100 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch100) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka320b0r130CompactBranch100_1 (by decide +kernel)
private theorem leaf_relativeHlawka320b0r130CompactBranch100_2_valid : leaf_relativeHlawka320b0r130CompactBranch100_2.Valid model_relativeHlawka320b0r130CompactBranch100 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320b0r130CompactBranch100) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320b0r130CompactBranch100_2 (by decide +kernel)

private theorem valid_relativeHlawka320b0r130CompactBranch100 : tree_relativeHlawka320b0r130CompactBranch100.Valid model_relativeHlawka320b0r130CompactBranch100 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) := by
  exact ⟨⟨leaf_relativeHlawka320b0r130CompactBranch100_0_valid,leaf_relativeHlawka320b0r130CompactBranch100_1_valid⟩,leaf_relativeHlawka320b0r130CompactBranch100_2_valid⟩

theorem middlePrimal_replay_relativeHlawka320b0r130CompactBranch100 (p : ℝ) (hpa : (413/128 : ℝ)≤p) (hpb : p≤(1033/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hRegion : (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320b0r130CompactBranch100.orders model_relativeHlawka320b0r130CompactBranch100.signs := by
    simpa only [model_relativeHlawka320b0r130CompactBranch100,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320b0r130CompactBranch100.orders model_relativeHlawka320b0r130CompactBranch100.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320b0r130CompactBranch100.orders model_relativeHlawka320b0r130CompactBranch100.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320b0r130CompactBranch100.caps j).Valid (413/128 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320b0r130CompactBranch00_1_valid
    · exact cap_relativeHlawka320b0r130CompactBranch100_1_valid
    · exact cap_relativeHlawka320b0r130CompactBranch100_2_valid
    · exact cap_relativeHlawka320b0r130CompactBranch70_1_valid
  have hExtra : model_relativeHlawka320b0r130CompactBranch100.extra.eval (chartPoint p X)≤model_relativeHlawka320b0r130CompactBranch100.extra.bound := by
    simp only [model_relativeHlawka320b0r130CompactBranch100,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320b0r130CompactBranch100.signs i (model_relativeHlawka320b0r130CompactBranch100.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320b0r130CompactBranch100 p (413/128 : ℝ) (1033/320:ℚ) (1033/713:ℚ) supportGridRelative1033d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1033d320n128,support_relativeHlawka320b0r130CompactBranch100,hCap,hM,hExtra⟩
  exact ChartTree.sound data (by simpa only [model_relativeHlawka320b0r130CompactBranch100] using hRegion) tree_relativeHlawka320b0r130CompactBranch100 valid_relativeHlawka320b0r130CompactBranch100
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 12000000

private theorem expandRegion0 (X : Matrix3) :
    ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false false) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion1 (X : Matrix3) :
    (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false false) j
      a.loM=((![(0:ℚ),(1/16:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion2 (X : Matrix3) :
    ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) j
      a.loM=((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion3 (X : Matrix3) :
    (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(1/16:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) j
      a.loM=((![(1/16:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion4 (X : Matrix3) :
    (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion5 (X : Matrix3) :
    ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true) j
      a.loM=((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H

private theorem expandRegion6 (X : Matrix3) :
    (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).Contains X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) ↔
      (∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)) := by
  have bounds : ∀ j : Fin 3, let a := (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) j
      a.loM=((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiM=((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) j) ∧ a.loS=((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) j) ∧ a.hiS=((![(1/4:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) j) := by decide +kernel
  constructor <;> intro h j <;> have H := h j <;> have J := bounds j <;>
    simpa only [J.1,J.2.1,J.2.2.1,J.2.2.2,signedPair,signValue,if_true,one_mul] using H
theorem solution (p : ℝ) (ha : (413/128 : ℝ)≤p) (hb : p≤(1033/320 : ℝ))
    (i : Fin 7) (X : Fin 3 → Fin 3 → ℝ) :
    let R : Fin 7 → Prop := ![(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(1/16:ℚ),(1/16:ℚ),(1/16:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/16:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(1/8:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/8:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/8:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)),(∀ i : Fin 3,
      (((![(0:ℚ),(0:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 1)≤(((![(1/4:ℚ),(1/4:ℚ),(1/4:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0) ∧ (((![(0:ℚ),(1/8:ℚ),(0:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0)≤pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2) ∧ pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 2)≤(((![(1/4:ℚ),(1/4:ℚ),(1/8:ℚ)] : Fin 3 → ℚ) i) : ℝ)*pair X i ((![![0,1,2],![1,2,0],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0))]
    OrderedChart p (24207613/20650000 : ℝ) (59077707/25812500 : ℝ) (709413/1000000 : ℝ) X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true) →
    ((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) → R i → False := by
  intro R h he hr
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch00 p ha hb X h he ((expandRegion0 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch10 p ha hb X h he ((expandRegion1 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch20 p ha hb X h he ((expandRegion2 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch30 p ha hb X h he ((expandRegion3 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch60 p ha hb X h he ((expandRegion4 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch70 p ha hb X h he ((expandRegion5 X).mpr hr)
  · exact middlePrimal_replay_relativeHlawka320b0r130CompactBranch100 p ha hb X h he ((expandRegion6 X).mpr hr)

#print axioms solution
