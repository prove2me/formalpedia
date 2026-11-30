-- Prove2me | solution 1 for Hlawka330.b1r69
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:04:49.37128+00:00
-- url     : https://prove2.me/submissions/4b53814d-627d-4154-b232-2774788a3c28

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

def gridExponentsRelative543d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222244962440, 10222244962443), (10445922936550, 10445922936553), (10671021239370, 10671021239373),
  (10897527488425, 10897527488428), (11125429590283, 11125429590286), (11354715729700, 11354715729703), (11585374359325, 11585374359328),
  (11817394189931, 11817394189934), (12050764181122, 12050764181125), (12285473532511, 12285473532514), (12521511675318, 12521511675321),
  (12758868264371, 12758868264374), (12997533170488, 12997533170491), (13237496473212, 13237496473215), (13478748453884, 13478748453887),
  (13721279589025, 13721279589028), (13965080544023, 13965080544026), (14210142167091, 14210142167094), (14456455483498, 14456455483501),
  (14704011690045, 14704011690048), (14952802149778, 14952802149781), (15202818386925, 15202818386928), (15454052082043, 15454052082046),
  (15706495067368, 15706495067371), (15960139322350, 15960139322353), (16214976969378, 16214976969381), (16471000269661, 16471000269664),
  (16728201619284, 16728201619287), (16986573545413, 16986573545416), (17246108702644, 17246108702647), (17506799869500, 17506799869503),
  (17768639945048, 17768639945051), (18031621945654, 18031621945657), (18295739001853, 18295739001856), (18560984355331, 18560984355334),
  (18827351356022, 18827351356025), (19094833459307, 19094833459310), (19363424223311, 19363424223314), (19633117306296, 19633117306299),
  (19903906464148, 19903906464151), (20175785547943, 20175785547946), (20448748501608, 20448748501611), (20722789359648, 20722789359651),
  (20997902244961, 20997902244964), (21274081366714, 21274081366717), (21551321018302, 21551321018305), (21829615575364, 21829615575367),
  (22108959493863, 22108959493866), (22389347308236, 22389347308239), (22670773629593, 22670773629596), (22953233143981, 22953233143984),
  (23236720610692, 23236720610695), (23521230860637, 23521230860640), (23806758794756, 23806758794759), (24093299382487, 24093299382490),
  (24380847660275, 24380847660278), (24669398730127, 24669398730130), (24958947758213, 24958947758216), (25249489973501, 25249489973504),
  (25541020666442, 25541020666445), (25833535187682, 25833535187685), (26127028946822, 26127028946825), (26421497411201, 26421497411204),
  (26716936104727, 26716936104730)
]

def supportGridRelative543d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative543d160n64[i.val]!⟩

theorem supportGridValidRelative543d160n64 : supportGridRelative543d160n64.Valid (543/383:ℚ) (543/383:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (271/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1135287911039/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1560233783101/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6135287911039/5000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6135287911039/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(271/80:ℚ)) ⟨6135287911039, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13830809605179/10000000000000 : ℝ) ^ (271/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13830809605179/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(271/80:ℚ)) ⟨13830809605179, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (271/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(139656613/113481250:ℚ),(4904442861/2269625000:ℚ),(720403/1000000:ℚ),(1135287911039/5000000000000:ℚ),(1560233783101/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0690_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(1969/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_0_valid : cap_relativeHlawka330Band1Box0690_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_1_valid : cap_relativeHlawka330Band1Box0690_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(62486983103/62500000000:ℚ),(6437/3125000:ℚ),(372613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_2_valid : cap_relativeHlawka330Band1Box0690_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_2) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1969/5000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_3_valid : cap_relativeHlawka330Band1Box0690_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_3) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(62486983103/62500000000:ℚ),(372613/100000000:ℚ),(6437/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_4_valid : cap_relativeHlawka330Band1Box0690_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_4) (p:=(271/80:ℚ)) (caps:=![⟨(416882403/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_5 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997917293867/10000000000000:ℚ),(39377/100000000:ℚ),(372613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_5_valid : cap_relativeHlawka330Band1Box0690_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_5) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_6 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9995834830741/10000000000000:ℚ),(23287/6250000:ℚ),(23287/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_6_valid : cap_relativeHlawka330Band1Box0690_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_6) (p:=(271/80:ℚ)) (caps:=![⟨(416882403/5000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(416882403/5000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_7_valid : cap_relativeHlawka330Band1Box0690_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_7) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_8_valid : cap_relativeHlawka330Band1Box0690_8.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_8) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_9_valid : cap_relativeHlawka330Band1Box0690_9.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_9) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_10_valid : cap_relativeHlawka330Band1Box0690_10.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_10) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_11_valid : cap_relativeHlawka330Band1Box0690_11.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_11) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_12 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_12_valid : cap_relativeHlawka330Band1Box0690_12.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_12) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0690_13 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0690_13_valid : cap_relativeHlawka330Band1Box0690_13.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0690_13) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0690 : ChartReplay 64 74 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 31512571111268802802077722541267391184813325680112636047973049983568221193500603818295723285429986107577145501791676385500581576725376723348169337315476977378508469301910755197599313085956917422792272465828483772109526780511226958294545244292940774069116752996651897139605141346972710992301326854833914094993499721347883480935707164456722898864130076954595956565023956759188932727241555534982018813749108681468659422692284002944367573480251197884226670278698060935828833621580193979941007759888784838566431323310607043223079698367892027559935092796340100525029683262557750390370814130018648724667121499835237344252587869832472275854532064943929712955835278023495926610533310150843353041942492068632227441102396787327999572525352556782884853729936640992613339622528696720178086690752495397402458267307624811912864645205800849878595601657021983299914626599420452143340585869579300327117204052462648692864236094434588144056297992300190925512958984157021439136338206031369548452744127703904601325105682105818557212054175310013527226534482077038631637356836759067695934825109732995117161383424255108437722363733483305610983702171247275663102897342243602400214582869230222782342907278103502146555535611826900681130894156048754187445523655769255007314525447534595564497234602798769969106495129336408739261435552229162117735310687424885468984372397816050010722061641475158447618582521933345729797196012274787459048859625789833490569552695051963290739408159803677538034719698713930629010288072860169155186296875300304733016806871212964865459520823169371774212565391665321226577238327965271023943230789308945683369286993818021439690517714927623696601832768120264430451956037454855381196854471116977038050848214944487389797334400437317299642846887272352337732194257575779583465096712110802701720890570377967805765462689613275625770816788129655987411893463303806315597817477808665545949973770267110494032971108353815598558161187 j.val
  caps := ![cap_relativeHlawka330Band1Box0690_0,cap_relativeHlawka330Band1Box0690_1,cap_relativeHlawka330Band1Box0690_2,cap_relativeHlawka330Band1Box0690_3,cap_relativeHlawka330Band1Box0690_4,cap_relativeHlawka330Band1Box0690_5,cap_relativeHlawka330Band1Box0690_6,cap_relativeHlawka330Band1Box0690_7,cap_relativeHlawka330Band1Box0690_8,cap_relativeHlawka330Band1Box0690_9,cap_relativeHlawka330Band1Box0690_10,cap_relativeHlawka330Band1Box0690_11,cap_relativeHlawka330Band1Box0690_12,cap_relativeHlawka330Band1Box0690_13]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0690_0 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3806131342724779852704382600429439636796527585799765170385857148696065088521844129914120123476098702912170647161033688049355800526775280830669632758697691228735701334451053968082166262781113369414563284936722622094791351128008002531354123192864899 (-4974765114237177001816329/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_1 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3806270251009821479898691450515797569769687770663942747406439719847292388895374031756453187151360576209946129551041075023642734020127816164630241598776437419278090978374293876533710652164734100651389812394241105381504414131983300000118656135381250 (-9949893548846207788919499/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_2 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3806196460053226556986734665158350301563626533237902868449286507162681113324520161178753911506548855679393645699354533634765590492817436495832910212524476662715686117469905850436177085078054454752812853866124297753781470753380353592635244100239618 (-9949700441652036514178919/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_3 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3805595817815639187819575630585754594995259036258308265114968832885757140019877514305204197499605705050072143781300920128213014389920718951402103381519808971909877834842007422998801273336756320569405599998644887293686014920530136308783586413408385 (-9948130507296591297569913/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_4 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3806277153446636593175135507160546710640121758268456335004346235215679311859357391786921169604956426863895595269274986921841893068790162620893862244408138436483560869463042068057036006276470483860575226745328921305742619535720942341357203269402886 (-124373894398537253718399/28370312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_5 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3801352798741023672169933549219992365306613706413272390488272980513757196427144375929991509778783602140818402668570768798226248197475722243005376459993660628159800315491452434808098727277784056818049105829950146655547383818312565381220632826265857 (-9937038687695766156780651/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_6 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3799173321757932732878703270125429138353000358620928087364922407718601463847690472087166254199237840394037717125148352473301225073718019793300220179354482371561731103905795191499760614636504580708710623464281334565256089463237842101346096434168065 (-620708846141701272995817/141851562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_7 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3805693806371485170691881981483517395050092096087190875465267982855145171409805613600713069437515692452362636330621660778942329905908558284776018209065126458490334456371706106238740715252640301120193850986075519661719281346983261636482403204407424 (-4974193370063545924706457/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_8 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3798015197048053610410056316103104746343819159636049789468962250445277047629222545054396967631494287523934911272163600872547712540842659897892036435635786739162063534848853503507606097515282809320145261357164203333253082269831472670889077725413504 (-9928313956150984059500433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_9 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3805600245793973573309993675761357100060258875644285285710394407033335599975278711476140544437394518780883553430869879129779107915302473243977105149258451928486861238518177627450673945157769299612072571038278915955542075825103202654269897657073930 (-9948142022965427316297993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_10 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3804687196661434490107743760455387097108310390138033678825911723805952931991742821989526602756440568814225244365903919430146267558750234606376378713070865040371615793011474814048876373059555531603012047020494669246524391406581147512733536437977354 (-9945755155362909327275433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_11 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3805429846768896208709023181015803507209823599550617526330680767023262333393412436117158209662255090399221076544408633712963153517025894505129571880267116439896265439806212244323196369822364123865036275298965620827002686912436893627267224066736258 (-9947696619222941085017361/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_12 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3798813275025488446964775150571396495225480563187560001063411048782476635266230586586512756518111296828817943038878762657873325103113472947915894721831911047388000537455015827583428935528137253393778336474762626613040998856783871607978135212646530 (-4965200190907684861910493/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_13 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3802603780761267503505825392627912437986458856010685238244560586255491390331119223731408125146093215163619120757393971673668302093444033786594664969229095371231759252436752752545166710691778438990709166629323237669553874918318457321479622498005122 (-4970154487268470397667963/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0690_14 : ReplayLeaf 74 14 := (decodeReplayLeaf 16 3801568337098179954622391440443627288232848303475627058440329475996756607595032771312705587887522638803325651238826356420149671480656209854571642840269414872413064591959505097273680249041877137487287830990520264344518302145055494515890267579912322 (-4968801113194333952435493/1134812500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0690 : ChartTree 74 14 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 1 true
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band1Box0690_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band1Box0690_1)
                  (.split 1 true
                    (.leaf leaf_relativeHlawka330Band1Box0690_2)
                    (.split 0 false
                      (.leaf leaf_relativeHlawka330Band1Box0690_3)
                      (.leaf leaf_relativeHlawka330Band1Box0690_4)))))
              (.leaf leaf_relativeHlawka330Band1Box0690_5))
            (.leaf leaf_relativeHlawka330Band1Box0690_6))
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band1Box0690_7)
            (.leaf leaf_relativeHlawka330Band1Box0690_8)))
        (.leaf leaf_relativeHlawka330Band1Box0690_9))
      (.leaf leaf_relativeHlawka330Band1Box0690_10))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.leaf leaf_relativeHlawka330Band1Box0690_11)
          (.leaf leaf_relativeHlawka330Band1Box0690_12))
        (.leaf leaf_relativeHlawka330Band1Box0690_13))
      (.leaf leaf_relativeHlawka330Band1Box0690_14))

private def supportIndex_relativeHlawka330Band1Box0690 {n : ℕ} (start : ℕ) (h : start+n≤74)
    (j : Fin n) : Fin 74 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0690_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0690.support (supportIndex_relativeHlawka330Band1Box0690 0 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0690_through74 : ∀ j : Fin 10, ((model_relativeHlawka330Band1Box0690.support (supportIndex_relativeHlawka330Band1Box0690 64 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0690 : ∀ j, ((model_relativeHlawka330Band1Box0690.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0690 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0690_through64 a
    rwa [hEq] at hValid
  by_cases ht74 : j.val<74
  · let a : Fin 10 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0690 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0690_through74 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0690_0_valid : leaf_relativeHlawka330Band1Box0690_0.Valid model_relativeHlawka330Band1Box0690 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0690_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_1_valid : leaf_relativeHlawka330Band1Box0690_1.Valid model_relativeHlawka330Band1Box0690 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band1Box0690_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_2_valid : leaf_relativeHlawka330Band1Box0690_2.Valid model_relativeHlawka330Band1Box0690 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0690_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_3_valid : leaf_relativeHlawka330Band1Box0690_3.Valid model_relativeHlawka330Band1Box0690 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0690_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_4_valid : leaf_relativeHlawka330Band1Box0690_4.Valid model_relativeHlawka330Band1Box0690 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0690_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_5_valid : leaf_relativeHlawka330Band1Box0690_5.Valid model_relativeHlawka330Band1Box0690 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0690_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_6_valid : leaf_relativeHlawka330Band1Box0690_6.Valid model_relativeHlawka330Band1Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0690_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_7_valid : leaf_relativeHlawka330Band1Box0690_7.Valid model_relativeHlawka330Band1Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka330Band1Box0690_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_8_valid : leaf_relativeHlawka330Band1Box0690_8.Valid model_relativeHlawka330Band1Box0690 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band1Box0690_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_9_valid : leaf_relativeHlawka330Band1Box0690_9.Valid model_relativeHlawka330Band1Box0690 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0690_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_10_valid : leaf_relativeHlawka330Band1Box0690_10.Valid model_relativeHlawka330Band1Box0690 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0690_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_11_valid : leaf_relativeHlawka330Band1Box0690_11.Valid model_relativeHlawka330Band1Box0690 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band1Box0690_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_12_valid : leaf_relativeHlawka330Band1Box0690_12.Valid model_relativeHlawka330Band1Box0690 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0690_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_13_valid : leaf_relativeHlawka330Band1Box0690_13.Valid model_relativeHlawka330Band1Box0690 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0690_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0690_14_valid : leaf_relativeHlawka330Band1Box0690_14.Valid model_relativeHlawka330Band1Box0690 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0690) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0690_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0690 : tree_relativeHlawka330Band1Box0690.Valid model_relativeHlawka330Band1Box0690 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0690_0_valid,⟨leaf_relativeHlawka330Band1Box0690_1_valid,⟨leaf_relativeHlawka330Band1Box0690_2_valid,⟨leaf_relativeHlawka330Band1Box0690_3_valid,leaf_relativeHlawka330Band1Box0690_4_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0690_5_valid⟩,leaf_relativeHlawka330Band1Box0690_6_valid⟩,⟨leaf_relativeHlawka330Band1Box0690_7_valid,leaf_relativeHlawka330Band1Box0690_8_valid⟩⟩,leaf_relativeHlawka330Band1Box0690_9_valid⟩,leaf_relativeHlawka330Band1Box0690_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0690_11_valid,leaf_relativeHlawka330Band1Box0690_12_valid⟩,leaf_relativeHlawka330Band1Box0690_13_valid⟩,leaf_relativeHlawka330Band1Box0690_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0690 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0690.orders model_relativeHlawka330Band1Box0690.signs := by
    simpa only [model_relativeHlawka330Band1Box0690,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0690.orders model_relativeHlawka330Band1Box0690.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0690.orders model_relativeHlawka330Band1Box0690.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0690.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0690_0_valid
    · exact cap_relativeHlawka330Band1Box0690_1_valid
    · exact cap_relativeHlawka330Band1Box0690_2_valid
    · exact cap_relativeHlawka330Band1Box0690_3_valid
    · exact cap_relativeHlawka330Band1Box0690_4_valid
    · exact cap_relativeHlawka330Band1Box0690_5_valid
    · exact cap_relativeHlawka330Band1Box0690_6_valid
    · exact cap_relativeHlawka330Band1Box0690_7_valid
    · exact cap_relativeHlawka330Band1Box0690_8_valid
    · exact cap_relativeHlawka330Band1Box0690_9_valid
    · exact cap_relativeHlawka330Band1Box0690_10_valid
    · exact cap_relativeHlawka330Band1Box0690_11_valid
    · exact cap_relativeHlawka330Band1Box0690_12_valid
    · exact cap_relativeHlawka330Band1Box0690_13_valid
  have hExtra : model_relativeHlawka330Band1Box0690.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0690.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0690,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0690.signs i (model_relativeHlawka330Band1Box0690.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0690 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0690,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0690 valid_relativeHlawka330Band1Box0690
private def cap_relativeHlawka330Band1Box0691_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0691_6_valid : cap_relativeHlawka330Band1Box0691_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0691_6) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0691 : ChartReplay 64 148 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 1766834242268715533673348978560036793855494853833798064026261410768287937849043932239823427651952403485243489969728703149702025142587987103118388882872778665919188041627254796248198901785773245846941670046219753963877831304085966312360143710674827412910609412075189993908857847454317317148750150094581274297911474718562354189497462868090757798295209659177588967892227811029614741962003686649905538116273062302079658550821526497291402665083160575034519397428644364208171491839647798489068902475428427674900981942749097392435024355645243046546003539420494417077317529076693098324654191746375299131060227293677007890345952943036136367460233842700831706973975235610327983780290301006054372386459670444561199107157205756484730811511090242584324988505182557490387336613571213576451168906516623529397615533310709552701534892629516731988455383113246354913642682561754000903102281516804916703165398715419267951615355343589228094536599661594714146138123391238324642450353551042331877179583146352990368334072205569613732046254407588318790443653150008289137564409381347438102936626332531960889894132889500069032660425226952151626931304623499433753695834587931294108951275045307807091339571126559984990602347398920810064195241226536011232189829094757195063664426832797723741926641218489170926141570398544338701701517576195847563225926661252605472964205818779349579114782895190385522834518414839036159433905667881124773229614907930477632353228153940599314764492100655481634962512682927813328386896070965934065031340453887732533971317623775813873544152314627751879188743355597836176766010877811251283372200843994075532392241807162078650331702985846793850205736164619119643393794055921410007875376254601755817784499741539915594644816891819834339701720772811482918010331684452281707449776931244108105079789090137924949568062167916295759241023397536448543198485026891044802432924163669353823901189208995660505777181740558536575280213940273210225337698991148772454967750977468639659461207434687077086446179018738478994825836778736907210831842628104833059496186570072635326357387811056196103683593539493673501013995603064808567604534738380681785817298791895155923030249214710419715414784014985703651326987940317773231660875441662467132565987660557188697999133811076420495149317669479410207726158182898725511231821280606476708948317452409387963154845698756646904874155720845802601887204130910754154469569239865303620417774831781914966375369745034915650990560890239946706422078616067478202716872391067614777982703041642350449344562970573005657465982441240190794201329662186222433680149187307556789916335336767583599362058245780843177646271810642095158345725054397444091031609659939669648859795186683991037049451214482103620912519604758051322045459489361992766874145864145779775540153599973225977325536667419499176819358609250526023462697784442110084212008067524394048111396072129298566399679276449994556989375186369660484398889398435192092258223746854793346657029937222766014573004450105620255205643331669772726477371801059091900757621202871553607464475852526099532877099568454578898596808350733118331931401847448507165645805691049031168182185877899115503288537937523599719700985681127782974869917012362315739156723716166256202107582938072347116094528596428800869382850793175825117321819443042828218040912452530877504755191153999814437952865065505524518605361633051987604318975839980981040058065248180155885929552187085421894444374156331896533637678654133593867070122361672730736055636775086358996796397382614736778089654661606135709774429072188542090241987684458917893125684417853379577457571794285656674758091599573099856848186988247693346146128807343098039026740382936569542486968381530322777185663208649058644799381618950756611113995961190849483742364328986662747372807839782096854314825457272649688776553609706524058925706767632878968680884158291183 j.val
  caps := ![cap_relativeHlawka330Band1Box0690_8,cap_relativeHlawka330Band1Box0690_1,cap_relativeHlawka330Band1Box0690_9,cap_relativeHlawka330Band1Box0690_10,cap_relativeHlawka330Band1Box0690_13,cap_relativeHlawka330Band1Box0690_12,cap_relativeHlawka330Band1Box0691_6,cap_relativeHlawka330Band1Box0690_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0691_0 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805978004439755260387933376717061262795895992172208459525774616510948719012516194474068124223882597325690749425587391713181886084195066614522427333558125639008308174571509353310756000355883226538558659590170936207712901684272777570630183344500865 (-9949129439559782959749981/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_1 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805914502021054885801358794699863322511001556989643547784865650780163507009804923705521654078769818553741570350725923260016443862679794301849119041400530555252138666704101428656308370473029688134486552751284587933614231252945579642581451710251137 (-4974481799742251082798573/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_2 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3806080525161660472606582130964003772775138889749593549654906425766513879644988852867842880718840921365600209519169472948225255531717907169127390399214650522790592526571338255781087813744199271952053224197440581855554629355537500175736319679152257 (-4974698767643716178317737/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_3 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3806101961786185360312858331963876960880915143784300454731850775249909095406296776835626172960179822462770242929333199021996454139786635143546749593825587062564054898611470649161566171842841601707307549313127992509404172332303958161018378010947713 (-9949453550721790224597993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_4 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3789043618050996079178896724657072725770428777386689023169877812090878999412988269052893119833069080796583199978031766889323914626010427069625315734669756611429552406820650271886963075332901184025303660933161755462052625761183753119213200903880833 (-9904861585993163316777873/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_5 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3806034109529944155166486007160900980880898329264392088704634971263653433156889706117100224344690539747841752169504510103008889682805925989915017530146443208190222490743800884242590825161714926862462355433983673080389987932430588488414544369123457 (-62182975200541891899093/14185156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_6 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805346210072239566739935184407746809659427567124540264036045104126604994283878186067051815278135605618213766083170288164477042919525890587515144549419229196322102972295550530517486371464801691146097716829404142261906511505127572294412327523762434 (-9947478053802776710881849/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_7 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3804983897256765885833758309028366530396157547147071806654092114083491576226614662029286084366173483118376483231115998383082832193950199352163061668957984610643833681555508772170105049892022380725581663730670332241937106101800639748514702669168898 (-621658173496848423002067/141851562500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_8 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805965449818831045860268060837171695908584704016168570487819695181770160840051935302628724659456757689898268687023592484068951217660131836676525902327151289631954138407302632340154063439634107019230651276005851036173316281508218885981426090295554 (-1243637075714359443726009/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_9 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805616941876987625354719453507323793352215422543010915503394001386569363513603855979699604815743002349588856424327167686360708982240693593463716270552036642040105087902566292339878161475843296045720799286561910225968954158655047373173864628273410 (-9948185746464955595956479/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_10 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3804923572563693220019603056674855739288830922969151930314275468151913175250351152521214696160073854981134969214684270556813588748789395668979761741330481088772894109903271091488849610055487268811877284097099470008648102503647692300267816099737730 (-4973186554640625166308687/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_11 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3804875750397682740952064548348358483525634020252967815545209901107240770761732594996638126160317688683784162259843503392699453758815579362310900407643273245276548037045809605064406351099031565265714280530356219948379339392624530671267429461311750 (-1243281008780023621093089/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_12 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805438546443976582276156147961593748807834899951114068004695257114907998360073845281570714782063214948081666009579688903614537111543719428338589667099857587152862938262295218553280253584553191156343747457130832719466448578779928067631010207105154 (-79581754206222341031/18157000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_13 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805400856534271959930471461884938853418551838483769436589262956303233216253092467708300303377876620846762597430234835719922564371790739833874898618419823006764190285767183373724000624524093088097333698907648774473621744723961392219889531428323590 (-4973810341470971403521601/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_14 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3803015374370908720339222210654919937581052758836564746264195558105016826372001329545957251138485398894687238708948764166816718101759806192357375564611056882250704568630098114725352050460217140671981866021577400058027816056448210806783394323415303 (-9941384949474581617722993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_15 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805431357490915798886326651703304738930000652868798530665985033697953459094057069839302710859862933358279781682699996769681261459806425071570376283902126070004932766713149049927078444631725725101823354431330404903560525120936814554073063011172610 (-4973850165917440378074213/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_16 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3805268277653555792069089884183291917379299767286205081831375260822616221945850485052636790610684247813717113648889356083311820429317647552960431112962683910143490714282309229770856465398974909702430661800946984584118851158829294606204702713233670 (-9947274325862929069022649/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0691_17 : ReplayLeaf 148 8 := (decodeReplayLeaf 16 3803911154387944682372525484486361527988735723130401992039661394361034201261026844265047848960306732834843958189274577119405546051003331516612387208365064789163066831129345827369558655288091311408253885186183873207405853239998022261546446569128199 (-9943726628995720874293521/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0691 : ChartTree 148 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0691_0)
            (.leaf leaf_relativeHlawka330Band1Box0691_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0691_2)
            (.leaf leaf_relativeHlawka330Band1Box0691_3)))
        (.leaf leaf_relativeHlawka330Band1Box0691_4))
      (.leaf leaf_relativeHlawka330Band1Box0691_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0691_6)
              (.leaf leaf_relativeHlawka330Band1Box0691_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0691_8)
              (.leaf leaf_relativeHlawka330Band1Box0691_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0691_10)
              (.leaf leaf_relativeHlawka330Band1Box0691_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0691_12)
              (.leaf leaf_relativeHlawka330Band1Box0691_13))))
        (.leaf leaf_relativeHlawka330Band1Box0691_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band1Box0691_15)
          (.leaf leaf_relativeHlawka330Band1Box0691_16))
        (.leaf leaf_relativeHlawka330Band1Box0691_17)))

private def supportIndex_relativeHlawka330Band1Box0691 {n : ℕ} (start : ℕ) (h : start+n≤148)
    (j : Fin n) : Fin 148 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0691_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0691.support (supportIndex_relativeHlawka330Band1Box0691 0 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0691_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0691.support (supportIndex_relativeHlawka330Band1Box0691 64 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0691_through148 : ∀ j : Fin 20, ((model_relativeHlawka330Band1Box0691.support (supportIndex_relativeHlawka330Band1Box0691 128 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0691 : ∀ j, ((model_relativeHlawka330Band1Box0691.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0691 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0691_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0691 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0691_through128 a
    rwa [hEq] at hValid
  by_cases ht148 : j.val<148
  · let a : Fin 20 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0691 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0691_through148 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0691_0_valid : leaf_relativeHlawka330Band1Box0691_0.Valid model_relativeHlawka330Band1Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0691_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_1_valid : leaf_relativeHlawka330Band1Box0691_1.Valid model_relativeHlawka330Band1Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0691_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_2_valid : leaf_relativeHlawka330Band1Box0691_2.Valid model_relativeHlawka330Band1Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0691_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_3_valid : leaf_relativeHlawka330Band1Box0691_3.Valid model_relativeHlawka330Band1Box0691 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0691_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_4_valid : leaf_relativeHlawka330Band1Box0691_4.Valid model_relativeHlawka330Band1Box0691 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0691_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_5_valid : leaf_relativeHlawka330Band1Box0691_5.Valid model_relativeHlawka330Band1Box0691 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0691_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_6_valid : leaf_relativeHlawka330Band1Box0691_6.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0691_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_7_valid : leaf_relativeHlawka330Band1Box0691_7.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0691_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_8_valid : leaf_relativeHlawka330Band1Box0691_8.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0691_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_9_valid : leaf_relativeHlawka330Band1Box0691_9.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0691_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_10_valid : leaf_relativeHlawka330Band1Box0691_10.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0691_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_11_valid : leaf_relativeHlawka330Band1Box0691_11.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0691_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_12_valid : leaf_relativeHlawka330Band1Box0691_12.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0691_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_13_valid : leaf_relativeHlawka330Band1Box0691_13.Valid model_relativeHlawka330Band1Box0691 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0691_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_14_valid : leaf_relativeHlawka330Band1Box0691_14.Valid model_relativeHlawka330Band1Box0691 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0691_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_15_valid : leaf_relativeHlawka330Band1Box0691_15.Valid model_relativeHlawka330Band1Box0691 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0691_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_16_valid : leaf_relativeHlawka330Band1Box0691_16.Valid model_relativeHlawka330Band1Box0691 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0691_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0691_17_valid : leaf_relativeHlawka330Band1Box0691_17.Valid model_relativeHlawka330Band1Box0691 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0691) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0691_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0691 : tree_relativeHlawka330Band1Box0691.Valid model_relativeHlawka330Band1Box0691 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0691_0_valid,leaf_relativeHlawka330Band1Box0691_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0691_2_valid,leaf_relativeHlawka330Band1Box0691_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0691_4_valid⟩,leaf_relativeHlawka330Band1Box0691_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0691_6_valid,leaf_relativeHlawka330Band1Box0691_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0691_8_valid,leaf_relativeHlawka330Band1Box0691_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0691_10_valid,leaf_relativeHlawka330Band1Box0691_11_valid⟩,⟨leaf_relativeHlawka330Band1Box0691_12_valid,leaf_relativeHlawka330Band1Box0691_13_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0691_14_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0691_15_valid,leaf_relativeHlawka330Band1Box0691_16_valid⟩,leaf_relativeHlawka330Band1Box0691_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0691 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0691.orders model_relativeHlawka330Band1Box0691.signs := by
    simpa only [model_relativeHlawka330Band1Box0691,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0691.orders model_relativeHlawka330Band1Box0691.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0691.orders model_relativeHlawka330Band1Box0691.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0691.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0690_8_valid
    · exact cap_relativeHlawka330Band1Box0690_1_valid
    · exact cap_relativeHlawka330Band1Box0690_9_valid
    · exact cap_relativeHlawka330Band1Box0690_10_valid
    · exact cap_relativeHlawka330Band1Box0690_13_valid
    · exact cap_relativeHlawka330Band1Box0690_12_valid
    · exact cap_relativeHlawka330Band1Box0691_6_valid
    · exact cap_relativeHlawka330Band1Box0690_11_valid
  have hExtra : model_relativeHlawka330Band1Box0691.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0691.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0691,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0691.signs i (model_relativeHlawka330Band1Box0691.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0691 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0691,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0691 valid_relativeHlawka330Band1Box0691
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(543/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0690 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0691 p ha hb X h he ht

#print axioms solution
