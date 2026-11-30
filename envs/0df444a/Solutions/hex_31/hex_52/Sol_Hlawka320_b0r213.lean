-- Prove2me | solution 1 for Hlawka320.b0r213
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:09:33.969922+00:00
-- url     : https://prove2.me/submissions/c6b83467-b354-4576-91b3-828081fc4f48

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

def gridExponentsRelative13d4n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113042854953, 10113042854956), (10226475851839, 10226475851842), (10340297320500, 10340297320503),
  (10454505610640, 10454505610643), (10569099091449, 10569099091452), (10684076151220, 10684076151223), (10799435196991, 10799435196994),
  (10915174654182, 10915174654185), (11031292966255, 11031292966258), (11147788594375, 11147788594378), (11264660017081, 11264660017084),
  (11381905729965, 11381905729968), (11499524245365, 11499524245368), (11617514092054, 11617514092057), (11735873814949, 11735873814952),
  (11854601974822, 11854601974825), (11973697148015, 11973697148018), (12093157926166, 12093157926169), (12212982915943, 12212982915946),
  (12333170738780, 12333170738783), (12453720030625, 12453720030628), (12574629441684, 12574629441687), (12695897636186, 12695897636189),
  (12817523292139, 12817523292142), (12939505101102, 12939505101105), (13061841767953, 13061841767956), (13184532010676, 13184532010679),
  (13307574560137, 13307574560140), (13430968159876, 13430968159879), (13554711565900, 13554711565903), (13678803546482, 13678803546485),
  (13803242881960, 13803242881963), (13928028364549, 13928028364552), (14053158798148, 14053158798151), (14178632998160, 14178632998163),
  (14304449791305, 14304449791308), (14430608015449, 14430608015452), (14557106519430, 14557106519433), (14683944162886, 14683944162889),
  (14811119816092, 14811119816095), (14938632359799, 14938632359802), (15066480685071, 15066480685074), (15194663693135, 15194663693138),
  (15323180295226, 15323180295229), (15452029412438, 15452029412441), (15581209975580, 15581209975583), (15710720925030, 15710720925033),
  (15840561210599, 15840561210602), (15970729791391, 15970729791394), (16101225635668, 16101225635671), (16232047720723, 16232047720726),
  (16363195032746, 16363195032749), (16494666566698, 16494666566701), (16626461326191, 16626461326194), (16758578323362, 16758578323365),
  (16891016578756, 16891016578759), (17023775121209, 17023775121212), (17156852987731, 17156852987734), (17290249223398, 17290249223401),
  (17423962881236, 17423962881239), (17557993022120, 17557993022123), (17692338714660, 17692338714663), (17826999035102, 17826999035105),
  (17961973067225, 17961973067228), (18097259902237, 18097259902240), (18232858638681, 18232858638684), (18368768382339, 18368768382342),
  (18504988246130, 18504988246133), (18641517350025, 18641517350028), (18778354820949, 18778354820952), (18915499792697, 18915499792700),
  (19052951405840, 19052951405843), (19190708807643, 19190708807646), (19328771151976, 19328771151979), (19467137599233, 19467137599236),
  (19605807316250, 19605807316253), (19744779476221, 19744779476224), (19884053258622, 19884053258625), (20023627849131, 20023627849134),
  (20163502439554, 20163502439557), (20303676227744, 20303676227747), (20444148417536, 20444148417539), (20584918218663, 20584918218666),
  (20725984846694, 20725984846697), (20867347522960, 20867347522963), (21009005474483, 21009005474486), (21150957933909, 21150957933912),
  (21293204139446, 21293204139449), (21435743334788, 21435743334791), (21578574769061, 21578574769064), (21721697696751, 21721697696754),
  (21865111377648, 21865111377651), (22008815076778, 22008815076781), (22152808064349, 22152808064352), (22297089615684, 22297089615687),
  (22441659011168, 22441659011171), (22586515536189, 22586515536192), (22731658481081, 22731658481084), (22877087141064, 22877087141067),
  (23022800816196, 23022800816199), (23168798811314, 23168798811317), (23315080435982, 23315080435985), (23461645004436, 23461645004439),
  (23608491835537, 23608491835540), (23755620252718, 23755620252721), (23903029583930, 23903029583933), (24050719161599, 24050719161602),
  (24198688322572, 24198688322575), (24346936408073, 24346936408076), (24495462763653, 24495462763656), (24644266739144, 24644266739147),
  (24793347688615, 24793347688618), (24942704970325, 24942704970328), (25092337946677, 25092337946680), (25242245984180, 25242245984183),
  (25392428453399, 25392428453402), (25542884728918, 25542884728921), (25693614189292, 25693614189295), (25844616217012, 25844616217015),
  (25995890198462, 25995890198465), (26147435523876, 26147435523879), (26299251587302, 26299251587305), (26451337786561, 26451337786564),
  (26603693523212, 26603693523215), (26756318202507, 26756318202510), (26909211233362, 26909211233365), (27062372028313, 27062372028316),
  (27215800003486, 27215800003489)
]

def supportGridRelative13d4n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative13d4n128[i.val]!⟩

theorem supportGridValidRelative13d4n128 : supportGridRelative13d4n128.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2079/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2378532650653/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1645636907767/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12378532650653/10000000000000 : ℝ) ^ (2079/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12378532650653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2079/640:ℚ)) ⟨12378532650653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (701208477921/500000000000 : ℝ) ^ (2079/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(701208477921/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(2079/640:ℚ)) ⟨701208477921, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2079/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(59021/50000:ℚ),(2267013/1000000:ℚ),(356527/500000:ℚ),(2378532650653/10000000000000:ℚ),(1645636907767/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0Box2130_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(14341/5000000:ℚ),(14341/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_0_valid : cap_relativeHlawka320Band0Box2130_0.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_0) (p:=(2079/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(2912786339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1887/3125000:ℚ),(14341/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_1_valid : cap_relativeHlawka320Band0Box2130_1.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_1) (p:=(2079/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(122600289/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122600289/1000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997169552451/10000000000000:ℚ),(64157/12500000:ℚ),(57359/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_2_valid : cap_relativeHlawka320Band0Box2130_2.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_2) (p:=(2079/640:ℚ)) (caps:=![⟨(122600289/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122600289/1000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(2912786339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999716954967/1000000000000:ℚ),(64157/12500000:ℚ),(30189/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_3_valid : cap_relativeHlawka320Band0Box2130_3.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_3) (p:=(2079/640:ℚ)) (caps:=![⟨(122600289/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122600289/1000000000000:ℚ),(122600289/1000000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(122600289/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994339614951/10000000000000:ℚ),(128303/25000000:ℚ),(128303/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_4_valid : cap_relativeHlawka320Band0Box2130_4.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_4) (p:=(2079/640:ℚ)) (caps:=![⟨(122600289/1000000000000:ℚ),(122600289/1000000000000:ℚ)⟩,⟨(122600289/1000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(122600289/1000000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(2912786339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623325916993/625000000000:ℚ),(1214823/50000000:ℚ),(286589/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_5_valid : cap_relativeHlawka320Band0Box2130_5.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_5) (p:=(2079/640:ℚ)) (caps:=![⟨(2912786339/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2912786339/2500000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1358233/100000000:ℚ),(14341/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_6_valid : cap_relativeHlawka320Band0Box2130_6.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_6) (p:=(2079/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124665183533/125000000000:ℚ),(169643/12500000:ℚ),(1214823/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_7_valid : cap_relativeHlawka320Band0Box2130_7.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_7) (p:=(2079/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110725014779/10000000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(2912786339/2500000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(110725014779/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0Box2130_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1358233/100000000:ℚ),(1358233/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0Box2130_8_valid : cap_relativeHlawka320Band0Box2130_8.Valid (2079/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0Box2130_8) (p:=(2079/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(110725014779/10000000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(110725014779/10000000000000:ℚ),(110725014779/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0Box2130 : ChartReplay 128 139 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative13d4n128 (by decide) (13/9:ℚ) 8024514461799584699477298288135068762271411565459990039822577836418639842706034527769690997638169547990888102759376452826715230434185316741264265537561502948492735427779419339639407478554958797928173658283487083366817690429087964293201237313568295438291697898323942972633347698365752540641965857218288675707891590289033622983258510686449292173192243051802419083446661556385819053293833117685573492053037837715589851478322921910401146957683035095019250392637890984274885234053498491579564238013739634169281020099135453270289459434712661371166061174045180293608729507779943933497052189246879643578224571505815555027332760929089733413668974599356561747182557499517842774010420983728756302456632394812234122751416367749312950687767644329758945776112181946239995875086476535517751141349561229624231090049727858302977994254223489168114693520256192950056578426999636000739394193906233611564218649874667979942190648526656135084264025565807214124466810177092249085359735965379686525683546474800642716412682627186826987090301694847056665304642432517967916610573531433919453207396955344110521200887482037224490252241359217438057997030036544618334868551417920709468771867897103158659477167769433991109383148768147736743855340222838153598783808720933302891307290452685571149430494878892160973601163261412548676569211705178646112648902624990588910701728803785740964605060044717739661749450136689720639562188803549967822995356712439724842090870648305539962891101480629315636559679312127832731757389268257769224658017643378980945915164347101403675965546564686975848067879018501294946918715978986094710834573440820358184630108031117512414116171313300919282667764232707886858569847002686158636894773085413436406567986122188468837000210553235944022927571461632164844861313672747940057301234024929990677730148580707117343044944092027921318108217568566256588049856653365551890173597769909628039545438966354611352098035154638500469573662511859400676893315951851586836713313218138216682100815633270639424363751364644857120148125056431352780497697515313302599232737245340172508582223955438558255249247331555416506398259403988374908314670781866270007585873766189963938944551024009594077600896963384390125582324562787508279924204303772737335117604673308528426429758769201009074231810304766479528784391471528739250531405461439031648782114284444045677318048324381962075223474221661576363910185881823597014199511703239484308494581842026308965465825365539982974560614705226092612397929172054162014737972506425480879986828544133295120740092235200553105447216455488442696853596467304877415627152346957162507465168401920210209285002220479670703684683910553062505483689741770717530913843382381608664840487230076875642173034690766723157591731842180231290741402306900299493829481190313586576522684376912524927516452140119373256177285308601013036152903344943291244165290529635727134599581110314907354866795120822038920287623415635940563917063133205419306458941050375794991630568523562421952592576486715097812816085213324981431921212617372313355093312900320018087367853143613155536913414696894116331568030765467138530596123940816507589260759478979114501271097935888099587069632657016461145001748265298414893952892200436258920343134378149680844631881275567385756214073796692197682528957065471877581912895428358494677228412116561921221953857058314968212940376775320232829509930904592361454508456578982871682671541346659656149008277272364875625061062715112735477119263839399968463401496734909550226997488882894865031151959820707048202520166743380391723664917512305871113471935823069395358464222181869147107540388884159922404090080020136718 j.val
  caps := ![cap_relativeHlawka320Band0Box2130_0,cap_relativeHlawka320Band0Box2130_1,cap_relativeHlawka320Band0Box2130_2,cap_relativeHlawka320Band0Box2130_3,cap_relativeHlawka320Band0Box2130_4,cap_relativeHlawka320Band0Box2130_5,cap_relativeHlawka320Band0Box2130_6,cap_relativeHlawka320Band0Box2130_7,cap_relativeHlawka320Band0Box2130_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0Box2130_0 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544528492533752836070674830376875314985633112107320203597169844712804345490832354403950567643994634724877303643190233148695361754324090583865699458415824715500662465856220449958785640008026526516483094037160571580630122538012643192493357328302336 (-510308944295227119/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_1 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544376873346198622545918439120974024010334262365019543150645626522239767000617742890901024385750324163608871081496755736195849710129521544470837047251203898281312380125773273656852850012694146121976646601215806071264608286640811110678248581300480 (-510287118116357163/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_2 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544469235764866662362467052968273781171000435233951276143330713408450706781792975146486860569319092341310018970860137959331744688977338051198692925196472357811815515553838167908296101510196706882961864845724297368331083499170735786381777031794817 (-1020600840178682751/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_3 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544534613562626700618898892898108629820546121783989153718986175436797909246306263897934690520809815154153376266846451909405431324931686128025871218531338043589684907504354173927405995638633333214953023271403131048692146317757430497053340650594435 (-510309827810752581/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_4 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544534561468763697826982604156188836720043445986017311486865591404527145623628851510936468571463816947263544075133274948824354182519094929484404184519767994107205681829659593020388082639078701084214132151066409053388492165105802518749123050012932 (-102061966083425811/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_5 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544544042551785812076730886265822447734278408246628590582508393671932793080575030226756840155476129451884113940979082515246070961828170844366202995063871079361705789824891829279866278841190089850902363723588266257819006640786810616365219248144644 (-510311192127403719/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_6 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544473481414681239913124317882824447424259234479842709859610897890968390468921189810210387098665366159543409963571447161868269945601645808116426846385675563775946768453207599903586271270519438124842135794461112449032784895341431681860803843653888 (-255150515219626497/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_7 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544485983941743037747277371405834339296896918715633059591203412141935501162794668677752751503733612631896382070803863456649447116605872199576467756969941609675226816498934717752816132148382325684194385117775002482966639451243206903200433697259776 (-1020605651608438443/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_8 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544031360801463421273806906656971272983768933930119388902380422467330554560426073473875368106884498634684255866982939082223143428861455886949296369963388364580213127648739892471242376697834484618564432394947780128502340277807001118178118074958080 (-127559342124744447/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_9 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3543363517480920690023651031486049467134985735198414188915503621833198228418210808437123283531539351925173355120222953626096879879698399323216258908145345286421985244376289166315954509928813066672866071743423470579640727112454360054693470842798208 (-127535304240578643/31250000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_10 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3542568851651496065485085932991403991892607651387883542013146582390193166202133688541359643570338680808804888541408174723993783243428845045725964603450533216798408922545352407823932689557740348731160972028676118350368228815851971375233948958199936 (-10200536177342151/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_11 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544186027479988781109738744401874141329471824848378785154269185571800039850473535175555521843380498141899612977489028975255325339225635173189322892468476648442350611138143037382264019005166014340283067930641633112022716399477253036946336613879936 (-510259644253186359/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_12 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544188710313921323963010025801638788036019383340461605641100807927122265388985473698112405558189448752330111701105142887025608095464000547460105762640657422192575412299782398417499555441367766721026203222597535940160519512257674338889942585716866 (-1275650071490949/312500000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_13 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3543461089285864234976189868246202190808303460307727446705352879878518289155158098831648846489695854505159288278111684368192649291296258565831977472254326840923105749672437205977495328551314779401835032699606859913038742214731761961421416405966978 (-204062109050838669/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_14 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3542740292553829115575251044084598068534547675564422825773320000069822308433866953550921637104583390803901265866210497518568824328578186046507649554101198765727359520463128047447875722947018000421262660610975848514463451567884419658906836248625408 (-510051505322111031/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_15 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3542502718492725931836516099447420540575972972835734590536697940611928214600590684419549272386794077790166523517837541200537139533592221009854619024633387581518501946675894498279858383109816992778196617981280597452147409345706389860711703307157765 (-510017296548971181/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_16 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3540954254469209596208232255096008048002082984380715315522684119316823951365596814446116579862322115253390499491359839232132513531086284886320990041340767639943563165341581350766172838594280422988990379029031843456231436300480091328724916049899650 (-203917748245911897/50000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0Box2130_17 : ReplayLeaf 139 9 := (decodeReplayLeaf 16 3544283547191069434371035788381649824928852208441510220899820144051388985508653911002288992156869061562740079558396358632117903546979592073013457227078316165770916107165371767763453535904011779398939826673258589648905056450401201484638528013402376 (-510273675676750959/125000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0Box2130 : ChartTree 139 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 1 false
                (.leaf leaf_relativeHlawka320Band0Box2130_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0Box2130_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band0Box2130_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0Box2130_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0Box2130_4)
                        (.leaf leaf_relativeHlawka320Band0Box2130_5))))))
              (.leaf leaf_relativeHlawka320Band0Box2130_6))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0Box2130_7)
              (.leaf leaf_relativeHlawka320Band0Box2130_8)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0Box2130_9)
              (.leaf leaf_relativeHlawka320Band0Box2130_10))
            (.leaf leaf_relativeHlawka320Band0Box2130_11)))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0Box2130_12)
          (.leaf leaf_relativeHlawka320Band0Box2130_13)))
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0Box2130_14)
          (.leaf leaf_relativeHlawka320Band0Box2130_15))
        (.leaf leaf_relativeHlawka320Band0Box2130_16)))
    (.leaf leaf_relativeHlawka320Band0Box2130_17)

private def supportIndex_relativeHlawka320Band0Box2130 {n : ℕ} (start : ℕ) (h : start+n≤139)
    (j : Fin n) : Fin 139 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0Box2130_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box2130.support (supportIndex_relativeHlawka320Band0Box2130 0 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box2130_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0Box2130.support (supportIndex_relativeHlawka320Band0Box2130 64 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box2130_through139 : ∀ j : Fin 11, ((model_relativeHlawka320Band0Box2130.support (supportIndex_relativeHlawka320Band0Box2130 128 (by decide) j)).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0Box2130 : ∀ j, ((model_relativeHlawka320Band0Box2130.support j).witness).Valid supportGridRelative13d4n128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box2130 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box2130_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box2130 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box2130_through128 a
    rwa [hEq] at hValid
  by_cases ht139 : j.val<139
  · let a : Fin 11 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0Box2130 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0Box2130_through139 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0Box2130_0_valid : leaf_relativeHlawka320Band0Box2130_0.Valid model_relativeHlawka320Band0Box2130 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0Box2130_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_1_valid : leaf_relativeHlawka320Band0Box2130_1.Valid model_relativeHlawka320Band0Box2130 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0Box2130_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_2_valid : leaf_relativeHlawka320Band0Box2130_2.Valid model_relativeHlawka320Band0Box2130 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0Box2130_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_3_valid : leaf_relativeHlawka320Band0Box2130_3.Valid model_relativeHlawka320Band0Box2130 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band0Box2130_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_4_valid : leaf_relativeHlawka320Band0Box2130_4.Valid model_relativeHlawka320Band0Box2130 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0Box2130_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_5_valid : leaf_relativeHlawka320Band0Box2130_5.Valid model_relativeHlawka320Band0Box2130 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 false true).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band0Box2130_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_6_valid : leaf_relativeHlawka320Band0Box2130_6.Valid model_relativeHlawka320Band0Box2130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box2130_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_7_valid : leaf_relativeHlawka320Band0Box2130_7.Valid model_relativeHlawka320Band0Box2130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0Box2130_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_8_valid : leaf_relativeHlawka320Band0Box2130_8.Valid model_relativeHlawka320Band0Box2130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0Box2130_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_9_valid : leaf_relativeHlawka320Band0Box2130_9.Valid model_relativeHlawka320Band0Box2130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0Box2130_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_10_valid : leaf_relativeHlawka320Band0Box2130_10.Valid model_relativeHlawka320Band0Box2130 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0Box2130_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_11_valid : leaf_relativeHlawka320Band0Box2130_11.Valid model_relativeHlawka320Band0Box2130 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band0Box2130_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_12_valid : leaf_relativeHlawka320Band0Box2130_12.Valid model_relativeHlawka320Band0Box2130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka320Band0Box2130_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_13_valid : leaf_relativeHlawka320Band0Box2130_13.Valid model_relativeHlawka320Band0Box2130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka320Band0Box2130_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_14_valid : leaf_relativeHlawka320Band0Box2130_14.Valid model_relativeHlawka320Band0Box2130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka320Band0Box2130_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_15_valid : leaf_relativeHlawka320Band0Box2130_15.Valid model_relativeHlawka320Band0Box2130 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka320Band0Box2130_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_16_valid : leaf_relativeHlawka320Band0Box2130_16.Valid model_relativeHlawka320Band0Box2130 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band0Box2130_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0Box2130_17_valid : leaf_relativeHlawka320Band0Box2130_17.Valid model_relativeHlawka320Band0Box2130 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0Box2130) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band0Box2130_17 (by decide +kernel)

private theorem valid_relativeHlawka320Band0Box2130 : tree_relativeHlawka320Band0Box2130.Valid model_relativeHlawka320Band0Box2130 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0Box2130_0_valid,⟨leaf_relativeHlawka320Band0Box2130_1_valid,⟨leaf_relativeHlawka320Band0Box2130_2_valid,⟨leaf_relativeHlawka320Band0Box2130_3_valid,⟨leaf_relativeHlawka320Band0Box2130_4_valid,leaf_relativeHlawka320Band0Box2130_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0Box2130_6_valid⟩,⟨leaf_relativeHlawka320Band0Box2130_7_valid,leaf_relativeHlawka320Band0Box2130_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box2130_9_valid,leaf_relativeHlawka320Band0Box2130_10_valid⟩,leaf_relativeHlawka320Band0Box2130_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0Box2130_12_valid,leaf_relativeHlawka320Band0Box2130_13_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0Box2130_14_valid,leaf_relativeHlawka320Band0Box2130_15_valid⟩,leaf_relativeHlawka320Band0Box2130_16_valid⟩⟩,leaf_relativeHlawka320Band0Box2130_17_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band0Box2130 (p : ℝ) (hpa : (2079/640 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (59021/50000 : ℝ) (2267013/1000000 : ℝ) (356527/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0Box2130.orders model_relativeHlawka320Band0Box2130.signs := by
    simpa only [model_relativeHlawka320Band0Box2130,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0Box2130.orders model_relativeHlawka320Band0Box2130.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0Box2130.orders model_relativeHlawka320Band0Box2130.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0Box2130.caps j).Valid (2079/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0Box2130_0_valid
    · exact cap_relativeHlawka320Band0Box2130_1_valid
    · exact cap_relativeHlawka320Band0Box2130_2_valid
    · exact cap_relativeHlawka320Band0Box2130_3_valid
    · exact cap_relativeHlawka320Band0Box2130_4_valid
    · exact cap_relativeHlawka320Band0Box2130_5_valid
    · exact cap_relativeHlawka320Band0Box2130_6_valid
    · exact cap_relativeHlawka320Band0Box2130_7_valid
    · exact cap_relativeHlawka320Band0Box2130_8_valid
  have hExtra : model_relativeHlawka320Band0Box2130.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0Box2130.extra.bound := by
    simp only [model_relativeHlawka320Band0Box2130,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0Box2130.signs i (model_relativeHlawka320Band0Box2130.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0Box2130 p (2079/640 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridRelative13d4n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative13d4n128,support_relativeHlawka320Band0Box2130,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0Box2130 valid_relativeHlawka320Band0Box2130
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2079/640 : ℝ)≤p) (hb : p≤(13/4 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (59021/50000 : ℝ) (2267013/1000000 : ℝ) (356527/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0Box2130 p ha hb X h he ht

#print axioms solution
