-- Prove2me | solution 1 for Hlawka330.b3r26
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:12:17.210524+00:00
-- url     : https://prove2.me/submissions/880650c7-33ce-450e-b408-71e576017dd7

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

def gridExponentsRelative111d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10220233750210, 10220233750213), (10441844269232, 10441844269235), (10664819107481, 10664819107484),
  (10889146112669, 10889146112672), (11114813418425, 11114813418428), (11341809433506, 11341809433509), (11570122831571, 11570122831574),
  (11799742541465, 11799742541468), (12030657737997, 12030657738000), (12262857833172, 12262857833175), (12496332467848, 12496332467851),
  (12731071503798, 12731071503801), (12967065016140, 12967065016143), (13204303286135, 13204303286138), (13442776794305, 13442776794308),
  (13682476213871, 13682476213874), (13923392404487, 13923392404490), (14165516406253, 14165516406256), (14408839433986, 14408839433989),
  (14653352871746, 14653352871749), (14899048267598, 14899048267601), (15145917328584, 15145917328587), (15393951915922, 15393951915925),
  (15643144040395, 15643144040398), (15893485857926, 15893485857929), (16144969665341, 16144969665344), (16397587896293, 16397587896296),
  (16651333117355, 16651333117358), (16906198024258, 16906198024261), (17162175438282, 17162175438285), (17419258302782, 17419258302785),
  (17677439679846, 17677439679849), (17936712747078, 17936712747081), (18197070794501, 18197070794504), (18458507221573, 18458507221576),
  (18721015534316, 18721015534319), (18984589342541, 18984589342544), (19249222357177, 19249222357180), (19514908387694, 19514908387697),
  (19781641339615, 19781641339618), (20049415212115, 20049415212118), (20318224095700, 20318224095703), (20588062169970, 20588062169973),
  (20858923701449, 20858923701452), (21130803041498, 21130803041501), (21403694624289, 21403694624292), (21677592964845, 21677592964848),
  (21952492657153, 21952492657156), (22228388372324, 22228388372327), (22505274856822, 22505274856825), (22783146930747, 22783146930750),
  (23061999486168, 23061999486171), (23341827485508, 23341827485511), (23622625959989, 23622625959992), (23904390008106, 23904390008109),
  (24187114794167, 24187114794170), (24470795546858, 24470795546861), (24755427557868, 24755427557871), (25041006180544, 25041006180547),
  (25327526828586, 25327526828589), (25614984974782, 25614984974785), (25903376149784, 25903376149787), (26192695940908, 26192695940911),
  (26482939990979, 26482939990982)
]

def supportGridRelative111d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative111d32n64[i.val]!⟩

theorem supportGridValidRelative111d32n64 : supportGridRelative111d32n64.Valid (111/79:ℚ) (111/79:ℚ) := by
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
private def cap_relativeHlawka330Band3Box0260_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(473959/50000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_0_valid : cap_relativeHlawka330Band3Box0260_0.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_0) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(172439/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_1_valid : cap_relativeHlawka330Band3Box0260_1.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_1) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001853/10000000000000:ℚ),(172439/100000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_2_valid : cap_relativeHlawka330Band3Box0260_2.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_2) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_3_valid : cap_relativeHlawka330Band3Box0260_3.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_3) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(947417/100000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_4_valid : cap_relativeHlawka330Band3Box0260_4.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_4) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(473959/50000000:ℚ),(473959/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_5_valid : cap_relativeHlawka330Band3Box0260_5.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_5) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(31277/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_6_valid : cap_relativeHlawka330Band3Box0260_6.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_6) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(677227461/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9988930151853/10000000000000:ℚ),(1058027/100000000:ℚ),(43087/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_7_valid : cap_relativeHlawka330Band3Box0260_7.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_7) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978850685447/10000000000000:ℚ),(861657/50000000:ℚ),(156709/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_8_valid : cap_relativeHlawka330Band3Box0260_8.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_8) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(677227461/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1992795759079/2000000000000:ℚ),(1194383/50000000:ℚ),(43017/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_9_valid : cap_relativeHlawka330Band3Box0260_9.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_9) (p:=(277/80:ℚ)) (caps:=![⟨(7598133383/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7598133383/2500000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9961247687197/10000000000000:ℚ),(861243/50000000:ℚ),(861243/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_10_valid : cap_relativeHlawka330Band3Box0260_10.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_10) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_11 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(430849/25000000:ℚ),(947417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_11_valid : cap_relativeHlawka330Band3Box0260_11.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_11) (p:=(277/80:ℚ)) (caps:=![⟨(746536283/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(41146915467/5000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0260_12 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996122609079/2000000000000:ℚ),(43087/25000000:ℚ),(430849/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0260_12_valid : cap_relativeHlawka330Band3Box0260_12.Valid (277/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0260_12) (p:=(277/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(746536283/1000000000000:ℚ)⟩,⟨(746536283/1000000000000:ℚ),(41146915467/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0260 : ChartReplay 64 144 13 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative111d32n64 (by decide) (111/79:ℚ) 49322225775959706988624799523236095865149180917847417928056523018796729709161375471491146619946790546195647723233446740387443683884630770898254744293371756072386982955629437124402427662663739796553126490875440280640779662054776774985922311755395130289800474869692478771150989117392964914388087837939216017651048517547784226864108544549765094100567808299861104585934142006353019234980439204966339842255493193423353020573336320476467481835214650270359193293797765722161593116531747874644337107955926461808172912977709090101906008215681922404756314371366179061093737576443351654077234302157664770140802090887174747376676878921975560062775597075923583529391417630141338356444294905121882409737385606059088880984922920185247687882202999917720280261640676695289641906281732978251946113675639572577934626529879147259670536518366960508153483914390032804302728306765103119752456993229408909391091691432694958212964991414163906842217493020694713554637731543912359893360902276494955798177399775880079790559353736285399971549165403021303653477714306565994935730779555190940315248809615934539983996716324804747264495544112794563362637798976731709752335818504350113118585992773174086641749590973101468845651800983378287101567499194584003298209223953411444608743202189423262254709784117771802765633259599344860257204882798006435969951645648209345753916009749832743784438220783863370306274699575894824467230624879731784771864049574220932869166679966881499470025305274691266691797557442605260839835316190682700050228102927560655429190860170201919747173189235649417726882982497434619413405842258505720796038416530861438119851104021784797668963285411718165554094300483063755929607135271909842779870304303706967214746105316711977249754361102705558541065678233186019234135111518308225931051428081973088305822568301484109580346765308823229467036349390648228410664355313145596689123448613480604456567495371500039652273159786356408531055792538033201317240426690391557980286550095981193556768620567427148789273137788465091081329025277130823369180869552210401729367788086825526795722672566936165064952010004483530418193162848535745741335814112481109347723591882583605245309371042879824929813764650290611250642476163853652498675100715309192192611125564563696091852004001867051268302159995427129112402469364984876419812514879271953838242293569392463390949349540717621731593768086699088890346702059670492507888455954841027387390677963615191307705923393910848950065260452819287426333291432839468573324509696859335723728915320044531081042264071552447070820827710070853382692696894316278871905871676238468020020607616171467408224256333818518379165353945394859668864906909456275369898890025065124747744261225668024989620925502953564278539453659666407784837461280393819830617931459191042929565078226434666900886625039069416272494718242760620294928218230028677178453247585637862741841678377559490651459408398490893332443288395566849295463802958970887027431370652374825845312709587651760323261181681979751060151092091834329974286120825937170074013036592107482778333254735999579807691500140978779207356450287857827625642422334082745849723026944541743426269303828047456304203115304817694058097020133974601058951698532865239389182647351733742108453814833137564256017117164363580885514215293964673600168605024753949384407138175401963279413296797959190238699859421760325367148471996394609331934691498664834316585580129458490732230872938173442803879800081226179766312482147958534191423549955494029240232470503515767463602285714975341173158433995113068903914700436286281100589463523991427993641581584799807426647559584715722086556923318358267063718082790162668574415879224220557017175627726725494358671766936822723650010437631577002583782083167126627728350337394343815307 j.val
  caps := ![cap_relativeHlawka330Band3Box0260_0,cap_relativeHlawka330Band3Box0260_1,cap_relativeHlawka330Band3Box0260_2,cap_relativeHlawka330Band3Box0260_3,cap_relativeHlawka330Band3Box0260_4,cap_relativeHlawka330Band3Box0260_5,cap_relativeHlawka330Band3Box0260_6,cap_relativeHlawka330Band3Box0260_7,cap_relativeHlawka330Band3Box0260_8,cap_relativeHlawka330Band3Box0260_9,cap_relativeHlawka330Band3Box0260_10,cap_relativeHlawka330Band3Box0260_11,cap_relativeHlawka330Band3Box0260_12]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0260_0 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953806139272299354596756910727207465255630655415593452923264439421178571513129290950386105388859154941746912973597961279152951743047525705282269585276012649079167238700965688893183411490533300500002501710113519573430019696470633541001072836460800 (-3626583637861207063704471/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_1 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953867089091724572478284814501914234498952087690789232872363745428292188392185162999219342104209983411814820774983468532953232711458460880188709260916304184045452872172747044190975566441946077744027412751157057712459809429478844261186950560071936 (-3626639629921820759311707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_2 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3937234065699014108311827671939156876746319692307198828262997803853641709961697356697719076681722241913101454728467325254053629756481559465094821244442413285224437616627384148215562941956821957627924519973436416801828125787105121696834000069800066 (-3611383212000416376211707/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_3 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952207586999741479063246272855877275803462007579285023819221004598124342642541800682423063457906543476798142986681626037213121898335473482445102462197082165615640120702145189089368991471188787574040347288246350631291994496116574754024511616172293 (-3625117337105773671862743/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_4 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953507146547006185369127666361402161089204847344330975986634284189933739850582137903885468719590055233224491702814897122105668002438442273670305499893809590822003781101214821005329703573405968576464267958221076623892336238006993562355458558771457 (-3626309384210144855574207/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_5 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952854723009839484385782674056821262457422449745066424576318599332867303348518403032511962720373140700330608162639527200198652860391616571596353723006574630575082257568375200278688563845628264358068330027938441306978580550506328017070771266039936 (-3625710952284943294385001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_6 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953566715879068730658294734801499498410478074088339314439767304934692521953987783097527447935589889729072828423928761345099678785474446212618717051828389955932967931834476420369781780531582848171079517014735062966384297124411396690877742953644289 (-3626364132364909774685001/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_7 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953783817052107698881218498814613734699009943952683029362004323889313279903062440809588973361431941439234350159673698177316347673970362115077964726710664099580623357517663065070017211996740504649070100378905607065925406450383714969395073605288193 (-3626563128325021096453071/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_8 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952206232559310192776608980318121487202208651496479886679887330889920215569635930730082851421113419117546427253186344793350472205672287835739985629122630781474665753041697562171130116318900760323301870716207558903481557693327594362570884627677441 (-453139514160493211364967/99546875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_9 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953618314850129640567106816691009668340196364368703865183340571054883645792977726940958228263581329919482700736890661162669631389478992433589841100653751502904374506393570522963905861691042321333985593905063733687550866708962987108707777431658624 (-725282265348545695614159/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_10 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952682865356604691931252355677734832894119630876091275799501233633395737341508446994504030750525188557476688279267916580251888166967766759340823009417922735158665713940562734285166900771706377912459760898238828822073510664424384651980623539978497 (-906388327784590397587977/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_11 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952470791241320614200645326832719277348376860844775241487640265203797897139811679777912149768542843559348474996098833049160932808355215996498327205807854977496772510807414790718800812172114921386249539618142232991836312191524028882246039352492291 (-725071758744288245112723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_12 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953239358045504692342002703445302896396447851090544806064386577943328426045222549147671569730904051023241195638488930797384371256133816197588500758312858030874920653803519081583730694767578984097456184349626711928994379056664735476573478954057985 (-906515933853564959136661/199093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_13 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953107847088974983952159909529358523343891922078744205972825783040697614091403771947388251769088700109239321673694197888691920498591299948506293757025084798101213009421334802182853168289291726891914321836094796805194713716289324290530283631526147 (-3625943073915903395249409/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_14 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953884201925640867246655702493475278093411846259124620638434661686527355628565157111088948769322005368511621400873323744165179977526977446051764388190034024315607218391552026234673528772406244665232277108738148348178543328344349845279107104944258 (-3626655228548997731997501/796375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_15 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952199877108053703781292753375605722711235826089112283024819273610317422320663109300671106553041717336837231919036801494035869321923651219272301655181856607781891892579329386097518819453445358325679683495695092906754133521224954081559581207150848 (-725022054960768594948053/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_16 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3952925831132501975033972617765215975956099148109274169993150792838196136630530622434433368619644641311699588373586313528714024617152649633800569515060096041814686283843159343151618089387215812511594442001720029400120070256610248234394348360941824 (-725155222009881322947723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_17 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953811504940163317328828425742515853246100706834268385844188350645606008564580316465844063383734635123565277004445533492990029932233436275815989887939986427544168416710796386713520156926562482544165926728606375410998766819136051328136522284777728 (-725317714234978161987723/159275000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0260_18 : ReplayLeaf 144 13 := (decodeReplayLeaf 16 3953956794723391858097991535287531302657602426117941388414435107128693958776520470530520425693534207149402986498130422460427077931332387443314061428224762309467864575070786548099643343589560366877991256819005847080544057974200181784588847649505410 (-362672176029684126595553/79637500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0260 : ChartTree 144 13 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band3Box0260_0)
          (.leaf leaf_relativeHlawka330Band3Box0260_1))
        (.leaf leaf_relativeHlawka330Band3Box0260_2))
      (.leaf leaf_relativeHlawka330Band3Box0260_3))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0260_4)
              (.leaf leaf_relativeHlawka330Band3Box0260_5))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band3Box0260_6)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0260_7)
                  (.leaf leaf_relativeHlawka330Band3Box0260_8)))
              (.leaf leaf_relativeHlawka330Band3Box0260_9)))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0260_10)
              (.leaf leaf_relativeHlawka330Band3Box0260_11))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0260_12)
              (.leaf leaf_relativeHlawka330Band3Box0260_13))))
        (.leaf leaf_relativeHlawka330Band3Box0260_14))
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0260_15)
            (.leaf leaf_relativeHlawka330Band3Box0260_16))
          (.leaf leaf_relativeHlawka330Band3Box0260_17))
        (.leaf leaf_relativeHlawka330Band3Box0260_18)))

private def supportIndex_relativeHlawka330Band3Box0260 {n : ℕ} (start : ℕ) (h : start+n≤144)
    (j : Fin n) : Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0260_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0260.support (supportIndex_relativeHlawka330Band3Box0260 0 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0260_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0260.support (supportIndex_relativeHlawka330Band3Box0260 64 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0260_through144 : ∀ j : Fin 16, ((model_relativeHlawka330Band3Box0260.support (supportIndex_relativeHlawka330Band3Box0260 128 (by decide) j)).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0260 : ∀ j, ((model_relativeHlawka330Band3Box0260.support j).witness).Valid supportGridRelative111d32n64 (111/79:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0260 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0260_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0260 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0260_through128 a
    rwa [hEq] at hValid
  by_cases ht144 : j.val<144
  · let a : Fin 16 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0260 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0260_through144 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0260_0_valid : leaf_relativeHlawka330Band3Box0260_0.Valid model_relativeHlawka330Band3Box0260 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0260_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_1_valid : leaf_relativeHlawka330Band3Box0260_1.Valid model_relativeHlawka330Band3Box0260 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0260_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_2_valid : leaf_relativeHlawka330Band3Box0260_2.Valid model_relativeHlawka330Band3Box0260 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0260_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_3_valid : leaf_relativeHlawka330Band3Box0260_3.Valid model_relativeHlawka330Band3Box0260 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0260_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_4_valid : leaf_relativeHlawka330Band3Box0260_4.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0260_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_5_valid : leaf_relativeHlawka330Band3Box0260_5.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0260_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_6_valid : leaf_relativeHlawka330Band3Box0260_6.Valid model_relativeHlawka330Band3Box0260 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band3Box0260_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_7_valid : leaf_relativeHlawka330Band3Box0260_7.Valid model_relativeHlawka330Band3Box0260 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0260_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_8_valid : leaf_relativeHlawka330Band3Box0260_8.Valid model_relativeHlawka330Band3Box0260 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0260_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_9_valid : leaf_relativeHlawka330Band3Box0260_9.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0260_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_10_valid : leaf_relativeHlawka330Band3Box0260_10.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band3Box0260_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_11_valid : leaf_relativeHlawka330Band3Box0260_11.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band3Box0260_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_12_valid : leaf_relativeHlawka330Band3Box0260_12.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0260_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_13_valid : leaf_relativeHlawka330Band3Box0260_13.Valid model_relativeHlawka330Band3Box0260 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0260_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_14_valid : leaf_relativeHlawka330Band3Box0260_14.Valid model_relativeHlawka330Band3Box0260 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0260_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_15_valid : leaf_relativeHlawka330Band3Box0260_15.Valid model_relativeHlawka330Band3Box0260 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band3Box0260_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_16_valid : leaf_relativeHlawka330Band3Box0260_16.Valid model_relativeHlawka330Band3Box0260 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0260_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_17_valid : leaf_relativeHlawka330Band3Box0260_17.Valid model_relativeHlawka330Band3Box0260 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band3Box0260_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0260_18_valid : leaf_relativeHlawka330Band3Box0260_18.Valid model_relativeHlawka330Band3Box0260 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0260) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0260_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0260 : tree_relativeHlawka330Band3Box0260.Valid model_relativeHlawka330Band3Box0260 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0260_0_valid,leaf_relativeHlawka330Band3Box0260_1_valid⟩,leaf_relativeHlawka330Band3Box0260_2_valid⟩,leaf_relativeHlawka330Band3Box0260_3_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0260_4_valid,leaf_relativeHlawka330Band3Box0260_5_valid⟩,⟨⟨leaf_relativeHlawka330Band3Box0260_6_valid,⟨leaf_relativeHlawka330Band3Box0260_7_valid,leaf_relativeHlawka330Band3Box0260_8_valid⟩⟩,leaf_relativeHlawka330Band3Box0260_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0260_10_valid,leaf_relativeHlawka330Band3Box0260_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0260_12_valid,leaf_relativeHlawka330Band3Box0260_13_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0260_14_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0260_15_valid,leaf_relativeHlawka330Band3Box0260_16_valid⟩,leaf_relativeHlawka330Band3Box0260_17_valid⟩,leaf_relativeHlawka330Band3Box0260_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0260 (p : ℝ) (hpa : (277/80 : ℝ)≤p) (hpb : p≤(111/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0260.orders model_relativeHlawka330Band3Box0260.signs := by
    simpa only [model_relativeHlawka330Band3Box0260,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0260.orders model_relativeHlawka330Band3Box0260.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0260.orders model_relativeHlawka330Band3Box0260.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0260.caps j).Valid (277/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0260_0_valid
    · exact cap_relativeHlawka330Band3Box0260_1_valid
    · exact cap_relativeHlawka330Band3Box0260_2_valid
    · exact cap_relativeHlawka330Band3Box0260_3_valid
    · exact cap_relativeHlawka330Band3Box0260_4_valid
    · exact cap_relativeHlawka330Band3Box0260_5_valid
    · exact cap_relativeHlawka330Band3Box0260_6_valid
    · exact cap_relativeHlawka330Band3Box0260_7_valid
    · exact cap_relativeHlawka330Band3Box0260_8_valid
    · exact cap_relativeHlawka330Band3Box0260_9_valid
    · exact cap_relativeHlawka330Band3Box0260_10_valid
    · exact cap_relativeHlawka330Band3Box0260_11_valid
    · exact cap_relativeHlawka330Band3Box0260_12_valid
  have hExtra : model_relativeHlawka330Band3Box0260.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0260.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0260,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0260.signs i (model_relativeHlawka330Band3Box0260.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0260 p (277/80 : ℝ) (111/32:ℚ) (111/79:ℚ) supportGridRelative111d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative111d32n64,support_relativeHlawka330Band3Box0260,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0260 valid_relativeHlawka330Band3Box0260
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (277/80 : ℝ)≤p) (hb : p≤(111/32 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2406344963/1911300000 : ℝ) (3362896347/1592750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0260 p ha hb X h he ht

#print axioms solution
