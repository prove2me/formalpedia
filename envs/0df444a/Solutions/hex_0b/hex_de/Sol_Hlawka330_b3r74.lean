-- Prove2me | solution 1 for Hlawka330.b3r74
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:49:41.183456+00:00
-- url     : https://prove2.me/submissions/aef38bbf-510d-45c5-ba15-946671cf6ce6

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

def gridExponentsRelative1117d320n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219670034106, 10219670034109), (10440701214695, 10440701214698), (10663081160180, 10663081160183),
  (10886797785300, 10886797785303), (11111839289760, 11111839289763), (11338194147465, 11338194147468), (11565851096312, 11565851096315),
  (11794799128498, 11794799128501), (12025027481316, 12025027481319), (12256525628405, 12256525628408), (12489283271429, 12489283271432),
  (12723290332152, 12723290332155), (12958536944891, 12958536944894), (13195013449326, 13195013449329), (13432710383641, 13432710383644),
  (13671618477973, 13671618477976), (13911728648163, 13911728648166), (14153031989785, 14153031989788), (14395519772432, 14395519772435),
  (14639183434258, 14639183434261), (14884014576748, 14884014576751), (15130004959713, 15130004959716), (15377146496496, 15377146496499),
  (15625431249373, 15625431249376), (15874851425147, 15874851425150), (16125399370917, 16125399370920), (16377067570017, 16377067570020),
  (16629848638121, 16629848638124), (16883735319491, 16883735319494), (17138720483380, 17138720483383), (17394797120568, 17394797120571),
  (17651958340031, 17651958340034), (17910197365733, 17910197365736), (18169507533542, 18169507533545), (18429882288253, 18429882288256),
  (18691315180727, 18691315180730), (18953799865125, 18953799865128), (19217330096248, 19217330096251), (19481899726966, 19481899726969),
  (19747502705739, 19747502705742), (20014133074226, 20014133074229), (20281784964972, 20281784964975), (20550452599175, 20550452599178),
  (20820130284530, 20820130284533), (21090812413146, 21090812413149), (21362493459525, 21362493459528), (21635167978616, 21635167978619),
  (21908830603926, 21908830603929), (22183476045695, 22183476045698), (22459099089129, 22459099089132), (22735694592686, 22735694592689),
  (23013257486418, 23013257486421), (23291782770369, 23291782770372), (23571265513010, 23571265513013), (23851700849737, 23851700849740),
  (24133083981401, 24133083981404), (24415410172892, 24415410172895), (24698674751762, 24698674751765), (24982873106884, 24982873106887),
  (25268000687157, 25268000687160), (25554053000248, 25554053000251), (25841025611363, 25841025611366), (26128914142063, 26128914142066),
  (26417714269109, 26417714269112)
]

def supportGridRelative1117d320n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative1117d320n64[i.val]!⟩

theorem supportGridValidRelative1117d320n64 : supportGridRelative1117d320n64.Valid (1117/797:ℚ) (1117/797:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0740_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_0_valid : cap_relativeHlawka330Band3Box0740_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(28989/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_1_valid : cap_relativeHlawka330Band3Box0740_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499582675969/2500000000000:ℚ),(74019/25000000:ℚ),(6501/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_2_valid : cap_relativeHlawka330Band3Box0740_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_2) (p:=(279/80:ℚ)) (caps:=![⟨(157968891/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(157968891/2500000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_3_valid : cap_relativeHlawka330Band3Box0740_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_3) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_4_valid : cap_relativeHlawka330Band3Box0740_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_4) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_5_valid : cap_relativeHlawka330Band3Box0740_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_5) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_6_valid : cap_relativeHlawka330Band3Box0740_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_6) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_7_valid : cap_relativeHlawka330Band3Box0740_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_7) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_8_valid : cap_relativeHlawka330Band3Box0740_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_8) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0740_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0740_9_valid : cap_relativeHlawka330Band3Box0740_9.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0740_9) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0740 : ChartReplay 64 84 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1117d320n64 (by decide) (1117/797:ℚ) 116070273534048569089667312082304514615804584578820072773788434280622701523809794551429473435001598700749507861289107431667176841494298160473665345959255514851400030059571147073359824733520812915694522443564465910658515485321235386206308249821343277979239613542309201597774990301906242335726912796946969191273693876097723836233242982030539868150317305683144211335759532466107000344308889324192959133124133394073951881091638883322973361010307452066284903936015019340814820917078938279845995253239198363400075058819855407890825383650007458298034538408817906483519588585057604848385618574836957536766083785801908744877109736902757217135113822248236457838536970063984537907167399518742390187286770228905188377288822644630071985743683760286938946211727688048839401020821495513991333237136338259323467090935285180950093937764733130535940157082540203877994839660444710278423266489611794844029598002230397810668098578743113824874585956711205041704119137913234540736903893145823195140430295007187521764827212313510814048419454815975828099735093204254367472864340732210651646711153726882700434420711857599453546309532187570067399628284784500375253133644449186686889250700155174720313540411808830344754539264035882706216754131791900809087916140360515360607113904025566803214007559857557965804139548470370252708341678138072158924835530787428144814259349368063354043081396226540885273649733148127666084365613610911311440572849676212800265494758808433341497746691255450012334194455625481916814186226763936957167248203669333695841271103837766377886790115686759019137703152665835435976389169203798422856428175114956800261822386346262273325184969862144261716201174418378171476222094164171158440594522191657551026223029981258768754995177211325201302920469654869926249553934258608867037286012283568195380310400295558978002655195966143933887545307856996722595199730586227586646578528411041862867915265810888888465747347151601651836813730460354229846212899456062014186965951158399426530786856571158910989894087139418369401586348815180765072227560497669831817829358935154708162717810338363175194929296341009752599751826966975935333158907137993696132397120325149244665075697623722326669983197814278 j.val
  caps := ![cap_relativeHlawka330Band3Box0740_0,cap_relativeHlawka330Band3Box0740_1,cap_relativeHlawka330Band3Box0740_2,cap_relativeHlawka330Band3Box0740_3,cap_relativeHlawka330Band3Box0740_4,cap_relativeHlawka330Band3Box0740_5,cap_relativeHlawka330Band3Box0740_6,cap_relativeHlawka330Band3Box0740_7,cap_relativeHlawka330Band3Box0740_8,cap_relativeHlawka330Band3Box0740_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0740_0 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3998721024943442275040371951614526554582884897549777013193948864007049327136444124826743800971617921156382660434816744703664287739747122077173333543644103256080528173375141936838842718167587874259619804557075955614789822397271036496769832485740800 (-32837897029053874769/7130000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_1 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3998988032037002764898663050082517650152480779056844161435881709426703001116629434504110411050343792719237668497730154370542229865785111828585034783858294900889670986775310387664920353276468756821729374567164904950578596148390725046718375777976449 (-164200447903729856062529/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_2 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3998638065467002683121322863946631216170955860169938442864551396608721229608637039694703802676136077789364322683982640115821428234864879322708749119020324156151863922204002800020931246724158100942678268217444216791071392103713342110294354163753218 (-164186079613895347401361/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_3 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 4000276860248539346008569906358295273404499542298388912693823698601228271901429375656642233713733360014236980558065199395635655790011045835660384956853459472030159816114359432512416911240052595441137465765919065051806626634111588048935437344006402 (-6570134719172348227/1426000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_4 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3995517408665482728242044983732134474977907717638441070900239425786012193562252958772057508709326949219620516947950581114283261200591628775927293435688153254915433919182690786091250635575382150444401518580532598115727121020257777231718886032892160 (-164057943697805320800169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_5 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3999300855682857568513374643927141694566399799078426711808357071308427942989664232437220678168982057389307811447780665464156648053091258599262326330457599766620386379840159321554970919471364228789346262479125134010013047256317611687305486836785408 (-16421329464642599187389/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_6 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3995201381247068552396330527512226293223736296091184885264858389309086920318149698633290269662508391284368844515491499652731359174325091084467738307118061572236941075662028787888337908983081288943036934026709049460079554451740151817814855555047680 (-82022483296345978174807/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_7 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 4000252402179975131141476256331476359019542858769777078370879421445102899739776007853530475147795787202019997897028836603809808561497649378210857931028722963034603403723808471670444458446265911748090896532232633926606090378614420623971942127001730 (-164252363096688541764831/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_8 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3999895585267021524371525342028748221831067203260903833919960347392288011430883667362159020440071596355204504938547157864135351585121420730068652428541040469840467263158683057463107132597596430275323010566462509147340429632744470165158961644396806 (-16423771202452337431483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_9 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3998448157290322069526604339453024281736265643919806898327189156596546026045544790792096681198552072875240869304152372277656163775179341401121390836780281914407944026553307244144836192118621638074048506853874684858865721459085067520336601592979718 (-16417828126806606642483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_10 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 4000108831494217109638051933854092303333005354068558813990781404704956989633089293794602463392092924320290889468609373685859104816353877956889263034480887678671155189926447688874030145080143863078244608163393541039120400496043291912320162584879232 (-32849293958153292183889/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_11 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3996523054639073295397132097973538426269095414404952287702797512265741427217407582154521167079518786404877216609597013399178772713242124577436682248649269223745209271415579850534665286746271207063152302440113736889718017793943386931840405864820864 (-164099236383252682930169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_12 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 4000151053569981368363634352259186180949806239162739196493290904371215010518439502295463152713168893745011059617109345826661413792235035057891191536094829688581576922705911281220062736216310030128856197661304379004751543554331179168796027605065856 (-32849640345933040209017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_13 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3997743171045633725292559582630287896761050562838876219872775729958034238738844063779473899422604342353347673657715818831789672636933165509778742701038798557184096992906587739519075168928080415860351252259409020577120480016689157415032832200024192 (-32829867242112252977017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0740_14 : ReplayLeaf 84 10 := (decodeReplayLeaf 16 3999897069942110160562324474994445510623979917304228362233798263247152214324094204237545442320573199503028511677678535714670918452170440757023654163940874774362485624188440828176887442166510518989925441395822155080496019261110654270286961092710528 (-32847555327812203031/7130000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0740 : ChartTree 84 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band3Box0740_0)
                (.split 0 false
                  (.leaf leaf_relativeHlawka330Band3Box0740_1)
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band3Box0740_2)
                    (.leaf leaf_relativeHlawka330Band3Box0740_3))))
              (.leaf leaf_relativeHlawka330Band3Box0740_4))
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band3Box0740_5)
              (.leaf leaf_relativeHlawka330Band3Box0740_6)))
          (.leaf leaf_relativeHlawka330Band3Box0740_7))
        (.leaf leaf_relativeHlawka330Band3Box0740_8))
      (.leaf leaf_relativeHlawka330Band3Box0740_9))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0740_10)
            (.leaf leaf_relativeHlawka330Band3Box0740_11))
          (.leaf leaf_relativeHlawka330Band3Box0740_12))
        (.leaf leaf_relativeHlawka330Band3Box0740_13))
      (.leaf leaf_relativeHlawka330Band3Box0740_14))

private def supportIndex_relativeHlawka330Band3Box0740 {n : ℕ} (start : ℕ) (h : start+n≤84)
    (j : Fin n) : Fin 84 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0740_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0740.support (supportIndex_relativeHlawka330Band3Box0740 0 (by decide) j)).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0740_through84 : ∀ j : Fin 20, ((model_relativeHlawka330Band3Box0740.support (supportIndex_relativeHlawka330Band3Box0740 64 (by decide) j)).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0740 : ∀ j, ((model_relativeHlawka330Band3Box0740.support j).witness).Valid supportGridRelative1117d320n64 (1117/797:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0740 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0740_through64 a
    rwa [hEq] at hValid
  by_cases ht84 : j.val<84
  · let a : Fin 20 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0740 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0740_through84 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0740_0_valid : leaf_relativeHlawka330Band3Box0740_0.Valid model_relativeHlawka330Band3Box0740 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0740_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_1_valid : leaf_relativeHlawka330Band3Box0740_1.Valid model_relativeHlawka330Band3Box0740 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0740_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_2_valid : leaf_relativeHlawka330Band3Box0740_2.Valid model_relativeHlawka330Band3Box0740 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0740_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_3_valid : leaf_relativeHlawka330Band3Box0740_3.Valid model_relativeHlawka330Band3Box0740 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0740_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_4_valid : leaf_relativeHlawka330Band3Box0740_4.Valid model_relativeHlawka330Band3Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0740_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_5_valid : leaf_relativeHlawka330Band3Box0740_5.Valid model_relativeHlawka330Band3Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false) leaf_relativeHlawka330Band3Box0740_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_6_valid : leaf_relativeHlawka330Band3Box0740_6.Valid model_relativeHlawka330Band3Box0740 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0740_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_7_valid : leaf_relativeHlawka330Band3Box0740_7.Valid model_relativeHlawka330Band3Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0740_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_8_valid : leaf_relativeHlawka330Band3Box0740_8.Valid model_relativeHlawka330Band3Box0740 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0740_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_9_valid : leaf_relativeHlawka330Band3Box0740_9.Valid model_relativeHlawka330Band3Box0740 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0740_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_10_valid : leaf_relativeHlawka330Band3Box0740_10.Valid model_relativeHlawka330Band3Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0740_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_11_valid : leaf_relativeHlawka330Band3Box0740_11.Valid model_relativeHlawka330Band3Box0740 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0740_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_12_valid : leaf_relativeHlawka330Band3Box0740_12.Valid model_relativeHlawka330Band3Box0740 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0740_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_13_valid : leaf_relativeHlawka330Band3Box0740_13.Valid model_relativeHlawka330Band3Box0740 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0740_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0740_14_valid : leaf_relativeHlawka330Band3Box0740_14.Valid model_relativeHlawka330Band3Box0740 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0740) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0740_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0740 : tree_relativeHlawka330Band3Box0740.Valid model_relativeHlawka330Band3Box0740 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0740_0_valid,⟨leaf_relativeHlawka330Band3Box0740_1_valid,⟨leaf_relativeHlawka330Band3Box0740_2_valid,leaf_relativeHlawka330Band3Box0740_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0740_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0740_5_valid,leaf_relativeHlawka330Band3Box0740_6_valid⟩⟩,leaf_relativeHlawka330Band3Box0740_7_valid⟩,leaf_relativeHlawka330Band3Box0740_8_valid⟩,leaf_relativeHlawka330Band3Box0740_9_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0740_10_valid,leaf_relativeHlawka330Band3Box0740_11_valid⟩,leaf_relativeHlawka330Band3Box0740_12_valid⟩,leaf_relativeHlawka330Band3Box0740_13_valid⟩,leaf_relativeHlawka330Band3Box0740_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0740 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(1117/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0740.orders model_relativeHlawka330Band3Box0740.signs := by
    simpa only [model_relativeHlawka330Band3Box0740,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0740.orders model_relativeHlawka330Band3Box0740.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0740.orders model_relativeHlawka330Band3Box0740.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0740.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0740_0_valid
    · exact cap_relativeHlawka330Band3Box0740_1_valid
    · exact cap_relativeHlawka330Band3Box0740_2_valid
    · exact cap_relativeHlawka330Band3Box0740_3_valid
    · exact cap_relativeHlawka330Band3Box0740_4_valid
    · exact cap_relativeHlawka330Band3Box0740_5_valid
    · exact cap_relativeHlawka330Band3Box0740_6_valid
    · exact cap_relativeHlawka330Band3Box0740_7_valid
    · exact cap_relativeHlawka330Band3Box0740_8_valid
    · exact cap_relativeHlawka330Band3Box0740_9_valid
  have hExtra : model_relativeHlawka330Band3Box0740.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0740.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0740,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0740.signs i (model_relativeHlawka330Band3Box0740.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0740 p (279/80 : ℝ) (1117/320:ℚ) (1117/797:ℚ) supportGridRelative1117d320n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1117d320n64,support_relativeHlawka330Band3Box0740,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0740 valid_relativeHlawka330Band3Box0740
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(1117/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0740 p ha hb X h he ht

#print axioms solution
