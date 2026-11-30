-- Prove2me | solution 1 for Hlawka330.b1r72
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:08:36.678393+00:00
-- url     : https://prove2.me/submissions/2be8f1f1-97fa-4630-ae23-612f9aa3747b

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
private def cap_relativeHlawka330Band1Box0720_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_0_valid : cap_relativeHlawka330Band1Box0720_0.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_0) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(205997/100000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_1_valid : cap_relativeHlawka330Band1Box0720_1.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_1) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(1074099/100000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_2_valid : cap_relativeHlawka330Band1Box0720_2.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_2) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(250000000159/250000000000:ℚ),(268689/25000000:ℚ),(268689/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_3_valid : cap_relativeHlawka330Band1Box0720_3.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_3) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(205997/100000000:ℚ),(205997/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_4_valid : cap_relativeHlawka330Band1Box0720_4.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_4) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9987405231367/10000000000000:ℚ),(606789/50000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_5_valid : cap_relativeHlawka330Band1Box0720_5.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_5) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249000813909/250000000000:ℚ),(1336727/50000000:ℚ),(102749/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_6_valid : cap_relativeHlawka330Band1Box0720_6.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_6) (p:=(271/80:ℚ)) (caps:=![⟨(34458138251/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(20587/10000000:ℚ),(485879/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_7_valid : cap_relativeHlawka330Band1Box0720_7.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_7) (p:=(271/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(20587/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_8_valid : cap_relativeHlawka330Band1Box0720_8.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_8) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(498914050449/500000000000:ℚ),(485879/25000000:ℚ),(7871/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_9_valid : cap_relativeHlawka330Band1Box0720_9.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_9) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(416882403/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_10 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4992662349563/5000000000000:ℚ),(606753/50000000:ℚ),(74477/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_10_valid : cap_relativeHlawka330Band1Box0720_10.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_10) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4978978903659/5000000000000:ℚ),(1336649/50000000:ℚ),(1452/390625:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_11_valid : cap_relativeHlawka330Band1Box0720_11.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_11) (p:=(271/80:ℚ)) (caps:=![⟨(34458138251/10000000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(34458138251/10000000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_12 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494050250267/2500000000000:ℚ),(971701/50000000:ℚ),(74477/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_12_valid : cap_relativeHlawka330Band1Box0720_12.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_12) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(416882403/5000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_13 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(311143441597/312500000000:ℚ),(242791/12500000:ℚ),(242791/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_13_valid : cap_relativeHlawka330Band1Box0720_13.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_13) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(2181336557/2500000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0720_14 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9978281006367/10000000000000:ℚ),(485879/25000000:ℚ),(1074099/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0720_14_valid : cap_relativeHlawka330Band1Box0720_14.Valid (271/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0720_14) (p:=(271/80:ℚ)) (caps:=![⟨(2181336557/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2181336557/2500000000000:ℚ),(5706920159/625000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5706920159/625000000000:ℚ),(5706920159/625000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0720 : ChartReplay 64 141 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 52316668400151816281174602647604805804734955814243246793890948774014399159629079249194881912933538367508185488509688937158068268667496607676313393382702615446082889502608371336328871342654224814341409011171782608034142835822843484032715658741949823034650225937682244304975790734821127305601069104254596412187140714165192516613249673473819571027505807514969265149348094665381516220574939887026629640549925769438026918573466121588652115915938805026092359059884155759319526591539881385554128125826195492995972529779344785727053984221714270799054990284218936053655192162655928152789519044691262921509351558241264924374270106348132242588759442988750876290142475282429931510748436395753274352064491736240240576908064172403171079729224984450587930015841741832401515254182357736684143336205225824450807215641568056623779006445531533192969784004915720097753070463313099053843604053142428237600267927663158164904418086909219731264239171801790155115053859758398121249833085501425093236444672617811558311644752153316146371226843098631709613789093061493801487046271687400221187909008119542820566991996029496655658171666821679623033701524810886597255020864239267952285348094140995220002886731692442155523101694386668537986564288064301308489754372686546841743673277740524592186113426767333166367781455655552262232829672878538109476732576204055468427138838095647862219072389967411553859800228065594741574555596785540130333516755684730992779189778911958208195058124707298139881398938129446869974934241403200968716010228771419506389435741671971678600476325271890184161422731057488175652335568983959838954627093018471970918751684532843194683508997198482039284815534260494021290806340298459081862064793263834579761128972848778087956017774106115181374238017080893816693703843378708844707329909582565314402005179260279354573829775112959377917434884441328673160473395892575440593159820946988774492932718790893126080362713666299314501850461479265108888219304150445567818561234648448488920958293565834350951452278527893327923687962070381345623803965939141507156326912034066694101505756032120364423712473064801679908270559683964563332512030469928957237647686446175861454601171048090424370398303243758810454308499736192238219909030523305118179637534754729465609243666904277557757822654817854761711116043675335966430194882428378936030334930513161792635648661137434372780745190399072938127357908030106425517553401778250574673005346287064556215353501776060547995065233079513676322447247088084483404236498984469016800541575165715054511510630373235834989289577283398256703489746805559702553136114076629920705963732494552843103554557739724115671354473742478526261205843587691095144778623022878912400999591581593482847191417191085263516293094894684365855948209387623054316966758793112630622346215977523843567897304185887684509602907457537287272980329774627562989398875397151771724485339319504829411687188465062821159444241583143256315891047082893198771724908059294648132855331464855267149026279651260059491771962033180312777365908144443274412899700452397521487086522173186767610220617894332401325259827701448710717596426560374212372008404117892420613648416648841092409975429132741904002659891275802778948185354703560263412594566850191290930752000510228232250811874546506448710043567733672729701826895406828765493199084489426740245530372444196971370189217413091449739480519535080367507909306939645825494777775331377018234194182175986121076895990182174275820739986658584011323550716632178999836873243479669104691887761017607783151424318470867870593197627381224912484832910084765617558307140012224321032233739262300973413151871617220470301645298740085803797547285704903607656726544094803 j.val
  caps := ![cap_relativeHlawka330Band1Box0720_0,cap_relativeHlawka330Band1Box0720_1,cap_relativeHlawka330Band1Box0720_2,cap_relativeHlawka330Band1Box0720_3,cap_relativeHlawka330Band1Box0720_4,cap_relativeHlawka330Band1Box0720_5,cap_relativeHlawka330Band1Box0720_6,cap_relativeHlawka330Band1Box0720_7,cap_relativeHlawka330Band1Box0720_8,cap_relativeHlawka330Band1Box0720_9,cap_relativeHlawka330Band1Box0720_10,cap_relativeHlawka330Band1Box0720_11,cap_relativeHlawka330Band1Box0720_12,cap_relativeHlawka330Band1Box0720_13,cap_relativeHlawka330Band1Box0720_14]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0720_0 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805914580161848661700447946525636121349322932879254033002314895065420878472387374934673392801323755289958582730055642646280687843965493745053069852147325615680895710427097966535812353846041095953243055536146667519342261984390559347612073527656704 (-248724095283371307123811/56740625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_1 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3787682197041707764426991519530107578040262310333783355381397765799515708999263506841906594461353519642241218260606697567317071380379251447782773516131632626533587015345313000946640383188553852211837870554465336389033273391481807826342625143754882 (-9901302747415693237800433/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_2 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3803593590200579243682318431042574904415016855284759593262432316509863336759079927134159813334028349186210798075833227378070966667334996794882467018286323548421351041460173882532846226010206924671306635428423488170717225835131032926082816431407363 (-497144815855466687235869/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_3 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3806036037002866124095618845617297839230060525268811344654089776912750554594622021422696845412215554314031240351452041361837917489004026563440993058000472954516849792940237517921433748730935556082235722813506687315736559914083832003382444593824004 (-9949281107216946491885079/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_4 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3804191940308204226137542472550144605617917316601411529407503995189777651424373306271492458975949291533449199947224630705725289678108107167023688501537177415927761604386550383472191574354869453087686034920951635864973763432710982693882810641203460 (-4972230253875258332086299/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_5 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3800725875149675559160444299299822958456862269694725475440175406481541120954414012950624097896176780273964762826131003030040605533711949841354083141216746633301251505327227681712319418623178555719650681574401089569262172263275244040820684514156674 (-4967699941831521597847993/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_6 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3806131316677848506424373965874393663887076019139156521237937720281866401847364611201322852519742528805578842996069516531398399235483281212388885287667150773596982380636606162835238501594080842991361153606734550644463110854334056138255803717828868 (-497476515540775753780471/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_7 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3804519011625523786735561989718649376559419104914226577047419304690999011545686313275821387526224849576819398310723835586781354335478611687215190723176498262691780863741696280400406581979821774768068247114547829291947081965676619855655692794642692 (-9945315493285089716234439/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_8 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3806151372815010229410912857762136556859407617280156932836818593348116455412389533386673866081315365413525546650603894869086425465512990689269346072336144152652299886667670729851205653674472581904971623627628421760289885502852088186408112897179908 (-4974791333012191568480763/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_9 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3804914534278505098222550928164478220826085544005472460362110395050973830281874850379715939831986327494549759736158578931186909078447352660230579090054781221444682145269517802779031189956406926144884120402972034313145284535616296751095527176454404 (-9946349293263957550405701/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_10 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805064981354146964373845104244115842315607529336546943357520076420212318482077061501063514190383623249971212114064257187157751627014385593180465384361030989357752880642567693557233995725472810639044780006611634306315472384641081434164280881365252 (-9946742718419264301884511/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_11 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3802333335472765072300850546881211273580466160886941440944882555027859599630745917476873255056607895947784884122084403863401167325117801124654047820963732280481815614844954406996391783540562809927883112426767502215237697658013604790674622986387586 (-9939601887147652996831479/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_12 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805763013068158119538968843940168312551264556993571772558278989055528467823544324273563466730361774633123175632279511081445938454479977817636292827260635794328509318648510420325143141854818700085025972411450359688176739955233749725568924336832769 (-9948567508339533171335079/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_13 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3806189166912440372269768137890910725614892187561137675057365330256683660960197155269342943610939225003851377066951699676808464380656393000426741956742498921742342238708781493542557762732649815511814884319284183028851799211378472955972444101591297 (-9949681447373978467547649/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_14 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3806004181605790250421246190533936265831194125801794526875765639598817146746030001942636646545553152204633171348243431006266584167545954377780670652028873594754493602390382214981766850137961482748136093583092113584493823244030154640533129165820032 (-9949197822399259531220553/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_15 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805065814855951498058556938433472890093703721666303737490419214498222262326988703155243505828735868904456152656127064086912237332562635387778435848769528157637995125566943401306937228428756961548200591708871104663950674917012845979979348457746560 (-9946745146772081625610149/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_16 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805393224783378448577073692817794916334192191092102264991771743749587108453366389142910349420793299886706431854330162855253185372765499345761744543967902917588520179490942187910029356968582336369347210436143424169066268602107590856636276156449025 (-9947600787111687115262933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_17 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805859100198012355534771152366218777160169439994216043609685616217259945574180546077630363420407153459764526380046803869787000291920539021575865111255530948661731963129712683478665142251137938781480658657226358881314888958039037118811815660011777 (-9948818907894945528947649/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_18 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3806256472183122435394783570597687618216235934610203763352604081709701984417330680076945420628728266022548757791301122209434189714374603074396210169514360156404677462126436001940841128638848005096984502688070587648508085707370449451327590292570369 (-9949857618950200243920209/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_19 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3805056411913723510540214515355335252905671783891376604370147339992251754478893613210579976766172465733542454994935192574846043009050131456648654145140126190397275413526010024278557532250616204888408650470807848853192824966279339420926309098557568 (-9946720270248656147468979/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0720_20 : ReplayLeaf 141 15 := (decodeReplayLeaf 16 3804222701734162656811342698744714362709401688822678150358484989550738217470878359111009928218183207550509492078961139569348331259262904536567654473892993107055086622154665551439276766706224923966731207694262080832937556404359023177214028840530048 (-9944540923854844840457709/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0720 : ChartTree 141 15 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0720_0)
        (.leaf leaf_relativeHlawka330Band1Box0720_1))
      (.leaf leaf_relativeHlawka330Band1Box0720_2))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0720_3)
                (.leaf leaf_relativeHlawka330Band1Box0720_4))
              (.leaf leaf_relativeHlawka330Band1Box0720_5))
            (.split 0 true
              (.split 2 true
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0720_6)
                  (.leaf leaf_relativeHlawka330Band1Box0720_7))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band1Box0720_8)
                    (.leaf leaf_relativeHlawka330Band1Box0720_9))
                  (.leaf leaf_relativeHlawka330Band1Box0720_10)))
              (.leaf leaf_relativeHlawka330Band1Box0720_11)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0720_12)
            (.leaf leaf_relativeHlawka330Band1Box0720_13)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0720_14)
          (.leaf leaf_relativeHlawka330Band1Box0720_15)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0720_16)
            (.leaf leaf_relativeHlawka330Band1Box0720_17))
          (.leaf leaf_relativeHlawka330Band1Box0720_18))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band1Box0720_19)
          (.leaf leaf_relativeHlawka330Band1Box0720_20))))

private def supportIndex_relativeHlawka330Band1Box0720 {n : ℕ} (start : ℕ) (h : start+n≤141)
    (j : Fin n) : Fin 141 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0720_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0720.support (supportIndex_relativeHlawka330Band1Box0720 0 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0720_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0720.support (supportIndex_relativeHlawka330Band1Box0720 64 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0720_through141 : ∀ j : Fin 13, ((model_relativeHlawka330Band1Box0720.support (supportIndex_relativeHlawka330Band1Box0720 128 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0720 : ∀ j, ((model_relativeHlawka330Band1Box0720.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0720 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0720_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0720 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0720_through128 a
    rwa [hEq] at hValid
  by_cases ht141 : j.val<141
  · let a : Fin 13 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0720 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0720_through141 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0720_0_valid : leaf_relativeHlawka330Band1Box0720_0.Valid model_relativeHlawka330Band1Box0720 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0720_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_1_valid : leaf_relativeHlawka330Band1Box0720_1.Valid model_relativeHlawka330Band1Box0720 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0720_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_2_valid : leaf_relativeHlawka330Band1Box0720_2.Valid model_relativeHlawka330Band1Box0720 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0720_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_3_valid : leaf_relativeHlawka330Band1Box0720_3.Valid model_relativeHlawka330Band1Box0720 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band1Box0720_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_4_valid : leaf_relativeHlawka330Band1Box0720_4.Valid model_relativeHlawka330Band1Box0720 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band1Box0720_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_5_valid : leaf_relativeHlawka330Band1Box0720_5.Valid model_relativeHlawka330Band1Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band1Box0720_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_6_valid : leaf_relativeHlawka330Band1Box0720_6.Valid model_relativeHlawka330Band1Box0720 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0720_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_7_valid : leaf_relativeHlawka330Band1Box0720_7.Valid model_relativeHlawka330Band1Box0720 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0720_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_8_valid : leaf_relativeHlawka330Band1Box0720_8.Valid model_relativeHlawka330Band1Box0720 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0720_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_9_valid : leaf_relativeHlawka330Band1Box0720_9.Valid model_relativeHlawka330Band1Box0720 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0720_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_10_valid : leaf_relativeHlawka330Band1Box0720_10.Valid model_relativeHlawka330Band1Box0720 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0720_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_11_valid : leaf_relativeHlawka330Band1Box0720_11.Valid model_relativeHlawka330Band1Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band1Box0720_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_12_valid : leaf_relativeHlawka330Band1Box0720_12.Valid model_relativeHlawka330Band1Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0720_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_13_valid : leaf_relativeHlawka330Band1Box0720_13.Valid model_relativeHlawka330Band1Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0720_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_14_valid : leaf_relativeHlawka330Band1Box0720_14.Valid model_relativeHlawka330Band1Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0720_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_15_valid : leaf_relativeHlawka330Band1Box0720_15.Valid model_relativeHlawka330Band1Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0720_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_16_valid : leaf_relativeHlawka330Band1Box0720_16.Valid model_relativeHlawka330Band1Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0720_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_17_valid : leaf_relativeHlawka330Band1Box0720_17.Valid model_relativeHlawka330Band1Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0720_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_18_valid : leaf_relativeHlawka330Band1Box0720_18.Valid model_relativeHlawka330Band1Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band1Box0720_18 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_19_valid : leaf_relativeHlawka330Band1Box0720_19.Valid model_relativeHlawka330Band1Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band1Box0720_19 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0720_20_valid : leaf_relativeHlawka330Band1Box0720_20.Valid model_relativeHlawka330Band1Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0720_20 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0720 : tree_relativeHlawka330Band1Box0720.Valid model_relativeHlawka330Band1Box0720 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band1Box0720_0_valid,leaf_relativeHlawka330Band1Box0720_1_valid⟩,leaf_relativeHlawka330Band1Box0720_2_valid⟩,⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0720_3_valid,leaf_relativeHlawka330Band1Box0720_4_valid⟩,leaf_relativeHlawka330Band1Box0720_5_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0720_6_valid,leaf_relativeHlawka330Band1Box0720_7_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0720_8_valid,leaf_relativeHlawka330Band1Box0720_9_valid⟩,leaf_relativeHlawka330Band1Box0720_10_valid⟩⟩,leaf_relativeHlawka330Band1Box0720_11_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0720_12_valid,leaf_relativeHlawka330Band1Box0720_13_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0720_14_valid,leaf_relativeHlawka330Band1Box0720_15_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band1Box0720_16_valid,leaf_relativeHlawka330Band1Box0720_17_valid⟩,leaf_relativeHlawka330Band1Box0720_18_valid⟩,⟨leaf_relativeHlawka330Band1Box0720_19_valid,leaf_relativeHlawka330Band1Box0720_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0720 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0720.orders model_relativeHlawka330Band1Box0720.signs := by
    simpa only [model_relativeHlawka330Band1Box0720,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0720.orders model_relativeHlawka330Band1Box0720.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0720.orders model_relativeHlawka330Band1Box0720.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0720.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0720_0_valid
    · exact cap_relativeHlawka330Band1Box0720_1_valid
    · exact cap_relativeHlawka330Band1Box0720_2_valid
    · exact cap_relativeHlawka330Band1Box0720_3_valid
    · exact cap_relativeHlawka330Band1Box0720_4_valid
    · exact cap_relativeHlawka330Band1Box0720_5_valid
    · exact cap_relativeHlawka330Band1Box0720_6_valid
    · exact cap_relativeHlawka330Band1Box0720_7_valid
    · exact cap_relativeHlawka330Band1Box0720_8_valid
    · exact cap_relativeHlawka330Band1Box0720_9_valid
    · exact cap_relativeHlawka330Band1Box0720_10_valid
    · exact cap_relativeHlawka330Band1Box0720_11_valid
    · exact cap_relativeHlawka330Band1Box0720_12_valid
    · exact cap_relativeHlawka330Band1Box0720_13_valid
    · exact cap_relativeHlawka330Band1Box0720_14_valid
  have hExtra : model_relativeHlawka330Band1Box0720.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0720.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0720,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0720.signs i (model_relativeHlawka330Band1Box0720.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0720 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0720,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0720 valid_relativeHlawka330Band1Box0720
private def model_relativeHlawka330Band1Box0721 : ChartReplay 64 113 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative543d160n64 (by decide) (543/383:ℚ) 721190330953919833180753357248974478938726801704231342407078658689232309270599071027453519175337879369988807509351851957740792623046938912995556245440378671250231253088181348080954954060313595938827691762150765383330088233104987968384555252939534727016118261782081437439896399048562271014609690847476462605948549113732506241319316165256852013392670522031601776774724449807473136470195917443032642698923843949602470997928206979529764847000447241016251433830735518827379703481601889657343041933856228525453778100619735134512869161328631434204948230488081118634931493078844928272479060703718154685475638991617207399797244206272391448964361741650064534060645194830118300939568255519367326702620610302083483838379359688463968553276800486715347917387775564475255626987545254600110749983758421480733707181500171290507223619014685209432280192589199665664383100606241209692167758431469769198696419998861573026757707956168264848234403340958128463826513891211287920599689082660566595849885774133869541480601721458530854069718959855203670628557449097709905819017247702380046447898207420872127860912785912597857411013970920140929359467209584204479182812427954805213096379364230409958565936201041202409014250971002554091647659170905140130625323496579706269272170323436664708835623361688890747322448838945911091375774253989734867280059119597439286503399796435311753021324963573987010988257021087827692456127784189913436979485099815319379806059973675354849471461155989469676532989842179189775547781887547745872881902424684314815435892880742156602361535075454257048795200555526927902695626725624554339875475017061224503026775672039277120683840746873004868854379438085195382723979547079416534212360287622286061735504458028732476005945337654307886281838647759484046624316363223470062506137057320145622300433191465937745347927384359771041182618978579049627677430772940600920699044994906290708307222808843273733689176518093774780980089440020621162080320292431217273667939772831334940746945702304467086149524217290044852208086185001795168737820483361899313511877768991005466828070459556828227692272542682295923771642688928302493662975433006570705121491628666101174020274842290808630928721083071395489622681529966702664557743890637062126599091455145834376641456868087944583051524320846035585224030232778308447305191624841582804952325316744930826635581030791549862813491848097353296940519608940624020014234782417000776752860161448345054549250095123135968836279650454209285367816745727898228225507999922807345677658462426616646361721176786920636109234510015307855438415395831750860080398726021113295689743145804015466468513578395779671877024538034213770222475352354291467828580391766615097980524157771931708656967508873924135417459262365309364063196228822409804752534523355522544062748533237178600760986785446215240868956861169962965062226118617191457256586318821505651887259794136924680430019661180926149550252061966059476810526169449814572429785339 j.val
  caps := ![cap_relativeHlawka330Band1Box0720_1,cap_relativeHlawka330Band1Box0720_4,cap_relativeHlawka330Band1Box0720_8,cap_relativeHlawka330Band1Box0720_0,cap_relativeHlawka330Band1Box0720_13,cap_relativeHlawka330Band1Box0720_3,cap_relativeHlawka330Band1Box0720_2,cap_relativeHlawka330Band1Box0720_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0721_0 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3805868555234102796422722181960210622430531672135046016560307362349825494411182512723217134932100980068982469032345207524962069007515213712842058670308783446034188361005675429491461576324621705342942748240287990152907258696772394191138134128836737 (-4974421644746793783380049/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_1 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3805914059223221139470149075764055279361087129441716477259724156568247386177469806635906648725679716076273066420168271491426636833553347907673153217956171518886454573328045878835279197064032838402601499369786851034368413439388696874163063264202881 (-1243620282546004422463509/283703125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_2 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3806028769909011744962297384932920618525570999178222968504849261178321598804391161203289397587381772628155811778009509489100394192314163565956183218695952844335794600006279231635297193237152865590088003653473127294076644195119955859510392178114689 (-9949262267352903092712933/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_3 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3806108108861990429027827965678732655492835711151675918339727677438632722150181116254980262955082331550239231460697244762465378943831489660101788473773648302527769561742352295581638104343088885570470985746500261384953958281104865278902660591681665 (-4974734931019530585061713/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_4 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3805874988826153907500970235106910915400148881775961870625754628722367775367607981766871951498870431666401069724491810384659493030081966811756764310924391903224354053336129308385558300018639647428339293536287564729734077633403822102233584376803459 (-2487215097922925920380753/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_5 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3806008349114811445197656260498181479007127891820156828319893687385045103874164102013012147959937752701345442896206132761803209798464834396236159852602608967275334629233035390547129371655649375945954471678782837006376570291245146029538221185355907 (-4974604343348359547742963/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_6 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3804538364495537525281589649533194444166217249016206460359725474601201914543768991970485417512093360883041639959243253369500152136190929889606340152868218160443997370174485355848409542296063530528733824928372777058920080537566131378515550582653188 (-4972683142776446192471187/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_7 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3804710326336498235290276064276889250666571445235161959651471808712245949564237472684525908790708984793016486200930265779905700026763393047158067838940170011059832935376630340527529418129874168226236049715203901306664195748368412565472038990168324 (-9945815790622917473397579/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_8 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3804813341950099737569028636636011276349389863025412267670563185187488135957459044892368485958412477545025906511927722555549289135146723321340344906415512209066464169695391680239260638367045596169535315601311772148300655440277314884173043630653700 (-9946084993469657531847993/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_9 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3805085740758455220414371581822017229287623639816752164331250459072451330663840384565178576247857167190309213893906078399985829009495794826570579865251190489326731439193719657553823467474981245807873634048804859248707776313194722544405988515823876 (-9946797248395672232432709/2269625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_10 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3802710260616741762932948011703396473639482590287742982561599417549193083631803028949862024174668846127348114622525287534608994818610605010141636682131342402684651875207711565161413757310428160625084505567550120603519779890780454249970166463774981 (-497029366240935459608247/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_11 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3805610273862554154959563317343443716692427219625287386006523674496385073421947155441550007590359949483262237874898056671348653704577577847779735137341235444353214925017762038743657818212718531438369101865517311344460450487371181965303947317780611 (-497408411297993178247119/113481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_12 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3803787092853789098109668151054522668963137999652430770994849160248572717963195306198670714858727307386654514205236303606615660367670820255941512266066749667692147791280279241367994819064879452276518476546405484278328854299503717207916103584194689 (-4971701063468319014454243/1134812500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_13 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3804812404260570339928651099239313288656714907651467499950844802227242057033816597628463134033359696679561768633159814383992716338295499912803245157206596685014821381219473024088111415829735234855483095603096458486967755648296754564944422145671428 (-2486520628261478529370569/567406250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0721_14 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3803335829767658317183342913415880316550488120330577512492666828243597915758677969018731722440817873952867934335237695180341853944572437666290032870310472719468269335007760402012853386360056419300728407261482607037340509556640618575752000054280453 (-9942222832185486542637933/2269625000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0721 : ChartTree 113 8 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0721_0)
            (.leaf leaf_relativeHlawka330Band1Box0721_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0721_2)
            (.leaf leaf_relativeHlawka330Band1Box0721_3)))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0721_4)
            (.leaf leaf_relativeHlawka330Band1Box0721_5))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0721_6)
              (.leaf leaf_relativeHlawka330Band1Box0721_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0721_8)
              (.leaf leaf_relativeHlawka330Band1Box0721_9)))))
      (.leaf leaf_relativeHlawka330Band1Box0721_10))
    (.split 2 true
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0721_11)
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band1Box0721_12)
          (.leaf leaf_relativeHlawka330Band1Box0721_13)))
      (.leaf leaf_relativeHlawka330Band1Box0721_14))

private def supportIndex_relativeHlawka330Band1Box0721 {n : ℕ} (start : ℕ) (h : start+n≤113)
    (j : Fin n) : Fin 113 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0721_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0721.support (supportIndex_relativeHlawka330Band1Box0721 0 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0721_through113 : ∀ j : Fin 49, ((model_relativeHlawka330Band1Box0721.support (supportIndex_relativeHlawka330Band1Box0721 64 (by decide) j)).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0721 : ∀ j, ((model_relativeHlawka330Band1Box0721.support j).witness).Valid supportGridRelative543d160n64 (543/383:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0721 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0721_through64 a
    rwa [hEq] at hValid
  by_cases ht113 : j.val<113
  · let a : Fin 49 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0721 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0721_through113 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0721_0_valid : leaf_relativeHlawka330Band1Box0721_0.Valid model_relativeHlawka330Band1Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0721_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_1_valid : leaf_relativeHlawka330Band1Box0721_1.Valid model_relativeHlawka330Band1Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0721_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_2_valid : leaf_relativeHlawka330Band1Box0721_2.Valid model_relativeHlawka330Band1Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0721_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_3_valid : leaf_relativeHlawka330Band1Box0721_3.Valid model_relativeHlawka330Band1Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0721_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_4_valid : leaf_relativeHlawka330Band1Box0721_4.Valid model_relativeHlawka330Band1Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0721_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_5_valid : leaf_relativeHlawka330Band1Box0721_5.Valid model_relativeHlawka330Band1Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0721_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_6_valid : leaf_relativeHlawka330Band1Box0721_6.Valid model_relativeHlawka330Band1Box0721 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0721_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_7_valid : leaf_relativeHlawka330Band1Box0721_7.Valid model_relativeHlawka330Band1Box0721 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0721_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_8_valid : leaf_relativeHlawka330Band1Box0721_8.Valid model_relativeHlawka330Band1Box0721 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0721_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_9_valid : leaf_relativeHlawka330Band1Box0721_9.Valid model_relativeHlawka330Band1Box0721 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0721_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_10_valid : leaf_relativeHlawka330Band1Box0721_10.Valid model_relativeHlawka330Band1Box0721 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0721_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_11_valid : leaf_relativeHlawka330Band1Box0721_11.Valid model_relativeHlawka330Band1Box0721 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band1Box0721_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_12_valid : leaf_relativeHlawka330Band1Box0721_12.Valid model_relativeHlawka330Band1Box0721 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_relativeHlawka330Band1Box0721_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_13_valid : leaf_relativeHlawka330Band1Box0721_13.Valid model_relativeHlawka330Band1Box0721 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_relativeHlawka330Band1Box0721_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0721_14_valid : leaf_relativeHlawka330Band1Box0721_14.Valid model_relativeHlawka330Band1Box0721 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0721) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band1Box0721_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0721 : tree_relativeHlawka330Band1Box0721.Valid model_relativeHlawka330Band1Box0721 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0721_0_valid,leaf_relativeHlawka330Band1Box0721_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0721_2_valid,leaf_relativeHlawka330Band1Box0721_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0721_4_valid,leaf_relativeHlawka330Band1Box0721_5_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0721_6_valid,leaf_relativeHlawka330Band1Box0721_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0721_8_valid,leaf_relativeHlawka330Band1Box0721_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band1Box0721_10_valid⟩,⟨⟨leaf_relativeHlawka330Band1Box0721_11_valid,⟨leaf_relativeHlawka330Band1Box0721_12_valid,leaf_relativeHlawka330Band1Box0721_13_valid⟩⟩,leaf_relativeHlawka330Band1Box0721_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0721 (p : ℝ) (hpa : (271/80 : ℝ)≤p) (hpb : p≤(543/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0721.orders model_relativeHlawka330Band1Box0721.signs := by
    simpa only [model_relativeHlawka330Band1Box0721,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0721.orders model_relativeHlawka330Band1Box0721.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0721.orders model_relativeHlawka330Band1Box0721.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0721.caps j).Valid (271/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0720_1_valid
    · exact cap_relativeHlawka330Band1Box0720_4_valid
    · exact cap_relativeHlawka330Band1Box0720_8_valid
    · exact cap_relativeHlawka330Band1Box0720_0_valid
    · exact cap_relativeHlawka330Band1Box0720_13_valid
    · exact cap_relativeHlawka330Band1Box0720_3_valid
    · exact cap_relativeHlawka330Band1Box0720_2_valid
    · exact cap_relativeHlawka330Band1Box0720_7_valid
  have hExtra : model_relativeHlawka330Band1Box0721.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0721.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0721,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0721.signs i (model_relativeHlawka330Band1Box0721.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0721 p (271/80 : ℝ) (543/160:ℚ) (543/383:ℚ) supportGridRelative543d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative543d160n64,support_relativeHlawka330Band1Box0721,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0721 valid_relativeHlawka330Band1Box0721
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (271/80 : ℝ)≤p) (hb : p≤(543/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (139656613/113481250 : ℝ) (4904442861/2269625000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0720 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0721 p ha hb X h he ht

#print axioms solution
