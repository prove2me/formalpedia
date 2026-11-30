-- Prove2me | solution 1 for Hlawka330.b2r39
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:18:44.426528+00:00
-- url     : https://prove2.me/submissions/d22a4697-03f3-4a6d-8a2a-c245401a6f91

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

def gridExponentsRelative549d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221223796235, 10221223796238), (10443851948815, 10443851948818), (10667871891456, 10667871891459),
  (10893271356798, 10893271356801), (11120038364985, 11120038364988), (11348161212847, 11348161212850), (11577628463636, 11577628463639),
  (11808428937282, 11808428937285), (12040551701134, 12040551701137), (12273986061166, 12273986061169), (12508721553599, 12508721553602),
  (12744747936936, 12744747936939), (12982055184365, 12982055184368), (13220633476524, 13220633476527), (13460473194594, 13460473194597),
  (13701564913714, 13701564913717), (13943899396685, 13943899396688), (14187467587955, 14187467587958), (14432260607875, 14432260607878),
  (14678269747192, 14678269747195), (14925486461789, 14925486461792), (15173902367642, 15173902367645), (15423509235986, 15423509235989),
  (15674298988688, 15674298988691), (15926263693805, 15926263693808), (16179395561317, 16179395561320), (16433686939039, 16433686939042),
  (16689130308692, 16689130308695), (16945718282121, 16945718282124), (17203443597670, 17203443597673), (17462299116689, 17462299116692),
  (17722277820171, 17722277820174), (17983372805523, 17983372805526), (18245577283453, 18245577283456), (18508884574966, 18508884574969),
  (18773288108475, 18773288108478), (19038781417019, 19038781417022), (19305358135571, 19305358135574), (19573011998446, 19573011998449),
  (19841736836801, 19841736836804), (20111526576219, 20111526576222), (20382375234376, 20382375234379), (20654276918787, 20654276918790),
  (20927225824627, 20927225824630), (21201216232631, 21201216232634), (21476242507051, 21476242507054), (21752299093691, 21752299093694),
  (22029380518000, 22029380518003), (22307481383230, 22307481383233), (22586596368646, 22586596368649), (22866720227801, 22866720227804),
  (23147847786856, 23147847786859), (23429973942964, 23429973942967), (23713093662686, 23713093662689), (23997201980477, 23997201980480),
  (24282293997198, 24282293997201), (24568364878683, 24568364878686), (24855409854350, 24855409854353), (25143424215844, 25143424215847),
  (25432403315730, 25432403315733), (25722342566217, 25722342566220), (26013237437918, 26013237437921), (26305083458653, 26305083458656),
  (26597876212279, 26597876212282)
]

def supportGridRelative549d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative549d160n64[i.val]!⟩

theorem supportGridValidRelative549d160n64 : supportGridRelative549d160n64.Valid (549/389:ℚ) (549/389:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (137/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448623229371/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (384667255523/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448623229371/2000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448623229371/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(137/40:ℚ)) ⟨2448623229371, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13781785168947/10000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13781785168947/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(137/40:ℚ)) ⟨13781785168947, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (137/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(28994111/23290000:ℚ),(4972372431/2329000000:ℚ),(361943/500000:ℚ),(448623229371/2000000000000:ℚ),(384667255523/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0390_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(17551/50000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_0_valid : cap_relativeHlawka330Band2Box0390_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(751430917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(751430917/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_1_valid : cap_relativeHlawka330Band2Box0390_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(12497603773/12500000000:ℚ),(17091/5000000:ℚ),(188451/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_2_valid : cap_relativeHlawka330Band2Box0390_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_2) (p:=(137/40:ℚ)) (caps:=![⟨(751430917/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(751430917/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(94177/50000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_3_valid : cap_relativeHlawka330Band2Box0390_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(188461/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_4_valid : cap_relativeHlawka330Band2Box0390_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_5_valid : cap_relativeHlawka330Band2Box0390_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_5) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_6_valid : cap_relativeHlawka330Band2Box0390_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_6) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_7_valid : cap_relativeHlawka330Band2Box0390_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_7) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_8_valid : cap_relativeHlawka330Band2Box0390_8.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_8) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0390_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0390_9_valid : cap_relativeHlawka330Band2Box0390_9.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0390_9) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0390 : ChartReplay 64 81 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative549d160n64 (by decide) (549/389:ℚ) 255969943249897792122384092771253229586053450881277643624838161938716461329047393458511714237832816977746012087882597013443383051428763836760915183677758862562828713766117095201624679445363532139092815995164673315246108149042038827473849946243658659925985116695869958365668701035912336132348849223582898357897481578193271811624178460724184714134996307974938716388133574094199621588738588103473327405475253171228147866989531482600050512532005207073929844626237305140703689250867434240914342214474848771366500355272169014941074222989118312002520332623916640185991972021799911512599413712788768759516975464319281546653271747715146156915897133597922415863191358105200250843176806815087961138791909686385220162670016620332273582278529753034411425397955130451716860490977154324394962480647586074213974451005597214255160429411809092960550723580816215737426799449659480821745698184375412513945428908765351724065536119842354068360528706753221436816737321643657773432965553840351257558273731480568837401632219359350402667024684736443674063766672465848654319823575337299905529559742883632009702586310999674275001565827035150027459064479126583412480751246517881583282018687125950008441769596282285690283630295424878587136339015447530080881767949507571011757906332325065306175327234660059442968857844189596748198499868136122995647092409290922983070129170296945308378748802706827479579837172550969059918774812226969161849303369771579061308045350702163827061433467100510848076740386746947165325656568949499506375227108833024965843925334967200765992763057927379706000281241846394815637350958899400781413315831840519916065676601969536173077828200578530171663192394208658032224714724967316108916735287114879332460397988016586050514437034967514626857912967074679151992377404541423665253328919556055042087114757794729050845491306748753788790561481746382829687895012889325473659296389663538084545733352440377401502949288109294953477272717070510399557942368767415175074135165034995739124374449649510172883519251483625115605621309116442452050915705729836899553859477915599394708432830788633239516807242022212103064141929 j.val
  caps := ![cap_relativeHlawka330Band2Box0390_0,cap_relativeHlawka330Band2Box0390_1,cap_relativeHlawka330Band2Box0390_2,cap_relativeHlawka330Band2Box0390_3,cap_relativeHlawka330Band2Box0390_4,cap_relativeHlawka330Band2Box0390_5,cap_relativeHlawka330Band2Box0390_6,cap_relativeHlawka330Band2Box0390_7,cap_relativeHlawka330Band2Box0390_8,cap_relativeHlawka330Band2Box0390_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0390_0 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3879454288056883920829219139674805089542000174139788441976421356206499927064444481520883784189282275811431189404586942834785830267063885318625567789531952853236716261795560582560008626617628167927394734718434194503408722914157691917464882218684545 (-26016258444819979084611/5822500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_1 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3880498587676639789548576270145823644458868449135128869812724954727962241825008995447249399521058035735267936686378442492585146670683316791087554588385121775501071319296379068822226836051884366193641872868600993039552279022558447416354256428052738 (-6505815487187401333131/1455625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_2 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3875497602898911271524006294916267005582522045523687938100149282095532956872956592379268544720082852522298006731977115077651033121709654858939900016014223107323023264241968681383718545223246536247906863463187706203695709776137826075852456100212993 (-103958897489848345302171/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_3 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3880551254571886886130576876974090796506454667454980016717948365404393300089510087935243834854859995560347043527193144565336297494685163703954440874262252484084809307655563668563288961400802315291782031910436327678603098070398871816909224322642177 (-52047230336647344749097/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_4 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3879541206666894307755767302990622876625426167151693624100754086485675898644837513793402603015380030148150948602117115779542566613202787855156558976705902131720340229887073041093245362294753730587184122102513254244038966561749327000249987229880448 (-104067365457982116743319/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_5 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3878779177642486159365299386804700501859285459292111570711268795070356834251488149123241780484577565849014308738047558926049307436349627255850583835522232441810332164762147107810861006975983103979330201520839976463016664191857501167762959044415616 (-104046924668637810643023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_6 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3876965321435154812756125883005043862864241425294819546616880016043301242673268422455501255015337124678822462290531527774513148616228549495212972029567650245789085426127727549846958782224865666766932067681417572094936412597975581855751605455532293 (-103998271411606719450069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_7 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3880549900131455864467788538976360212708169572504511482358007549866181094787332503351810690514333249198966243028798675703746384010308030686556868636905426343646948410832779787436460520024818643657720791786671608074423182233534467066205949186912518 (-104094423931007662959069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_8 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3876448914973646493556482430927343729372164702589503528876015478026211993446004846053274882491043084147284306963098145567998670621140212734294041079303675297674666039473709148637102581513749871698026183493573762902652371207042327772743527908880646 (-103984417421443326009069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_9 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3880508277135113133242634084386835359668296636006349696618088934816217151477027716549870853730650727954828232373450371670477193171623633942945322382206368166212940745738168222265128849727005661046351023301787703523459438168456047892921732399616130 (-52046653717860177205023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_10 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3875703008999761707259262084755981421149491324745712195725757292352619164422637951522094201535833556495941707449998259721458317275278170879551875457643958346945314444779257227548496615047860847351818773370253608078085827912668766946856011526746242 (-103964407530071920377069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0390_11 : ReplayLeaf 81 10 := (decodeReplayLeaf 16 3876755982247666180200050653788582192277358539370258850639021706894353523069776896179480511967840523603242410128998733752696025673855629204153891091698431719351124752123104231403501448032240318225516662202605552419244178148264690289888887139000450 (-103992653194365839862069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0390 : ChartTree 81 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0390_0)
                (.leaf leaf_relativeHlawka330Band2Box0390_1))
              (.leaf leaf_relativeHlawka330Band2Box0390_2))
            (.leaf leaf_relativeHlawka330Band2Box0390_3))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0390_4)
              (.leaf leaf_relativeHlawka330Band2Box0390_5))
            (.leaf leaf_relativeHlawka330Band2Box0390_6)))
        (.leaf leaf_relativeHlawka330Band2Box0390_7))
      (.leaf leaf_relativeHlawka330Band2Box0390_8))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band2Box0390_9)
        (.leaf leaf_relativeHlawka330Band2Box0390_10))
      (.leaf leaf_relativeHlawka330Band2Box0390_11))

private def supportIndex_relativeHlawka330Band2Box0390 {n : ℕ} (start : ℕ) (h : start+n≤81)
    (j : Fin n) : Fin 81 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0390_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0390.support (supportIndex_relativeHlawka330Band2Box0390 0 (by decide) j)).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0390_through81 : ∀ j : Fin 17, ((model_relativeHlawka330Band2Box0390.support (supportIndex_relativeHlawka330Band2Box0390 64 (by decide) j)).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0390 : ∀ j, ((model_relativeHlawka330Band2Box0390.support j).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0390 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0390_through64 a
    rwa [hEq] at hValid
  by_cases ht81 : j.val<81
  · let a : Fin 17 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0390 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0390_through81 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0390_0_valid : leaf_relativeHlawka330Band2Box0390_0.Valid model_relativeHlawka330Band2Box0390 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0390_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_1_valid : leaf_relativeHlawka330Band2Box0390_1.Valid model_relativeHlawka330Band2Box0390 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0390_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_2_valid : leaf_relativeHlawka330Band2Box0390_2.Valid model_relativeHlawka330Band2Box0390 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0390_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_3_valid : leaf_relativeHlawka330Band2Box0390_3.Valid model_relativeHlawka330Band2Box0390 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0390_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_4_valid : leaf_relativeHlawka330Band2Box0390_4.Valid model_relativeHlawka330Band2Box0390 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0390_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_5_valid : leaf_relativeHlawka330Band2Box0390_5.Valid model_relativeHlawka330Band2Box0390 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0390_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_6_valid : leaf_relativeHlawka330Band2Box0390_6.Valid model_relativeHlawka330Band2Box0390 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0390_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_7_valid : leaf_relativeHlawka330Band2Box0390_7.Valid model_relativeHlawka330Band2Box0390 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0390_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_8_valid : leaf_relativeHlawka330Band2Box0390_8.Valid model_relativeHlawka330Band2Box0390 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0390_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_9_valid : leaf_relativeHlawka330Band2Box0390_9.Valid model_relativeHlawka330Band2Box0390 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0390_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_10_valid : leaf_relativeHlawka330Band2Box0390_10.Valid model_relativeHlawka330Band2Box0390 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0390_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0390_11_valid : leaf_relativeHlawka330Band2Box0390_11.Valid model_relativeHlawka330Band2Box0390 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0390) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0390_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0390 : tree_relativeHlawka330Band2Box0390.Valid model_relativeHlawka330Band2Box0390 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0390_0_valid,leaf_relativeHlawka330Band2Box0390_1_valid⟩,leaf_relativeHlawka330Band2Box0390_2_valid⟩,leaf_relativeHlawka330Band2Box0390_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0390_4_valid,leaf_relativeHlawka330Band2Box0390_5_valid⟩,leaf_relativeHlawka330Band2Box0390_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0390_7_valid⟩,leaf_relativeHlawka330Band2Box0390_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0390_9_valid,leaf_relativeHlawka330Band2Box0390_10_valid⟩,leaf_relativeHlawka330Band2Box0390_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0390 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(549/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0390.orders model_relativeHlawka330Band2Box0390.signs := by
    simpa only [model_relativeHlawka330Band2Box0390,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0390.orders model_relativeHlawka330Band2Box0390.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0390.orders model_relativeHlawka330Band2Box0390.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0390.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0390_0_valid
    · exact cap_relativeHlawka330Band2Box0390_1_valid
    · exact cap_relativeHlawka330Band2Box0390_2_valid
    · exact cap_relativeHlawka330Band2Box0390_3_valid
    · exact cap_relativeHlawka330Band2Box0390_4_valid
    · exact cap_relativeHlawka330Band2Box0390_5_valid
    · exact cap_relativeHlawka330Band2Box0390_6_valid
    · exact cap_relativeHlawka330Band2Box0390_7_valid
    · exact cap_relativeHlawka330Band2Box0390_8_valid
    · exact cap_relativeHlawka330Band2Box0390_9_valid
  have hExtra : model_relativeHlawka330Band2Box0390.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0390.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0390,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0390.signs i (model_relativeHlawka330Band2Box0390.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0390 p (137/40 : ℝ) (549/160:ℚ) (549/389:ℚ) supportGridRelative549d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative549d160n64,support_relativeHlawka330Band2Box0390,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0390 valid_relativeHlawka330Band2Box0390
private def model_relativeHlawka330Band2Box0391 : ChartReplay 64 50 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative549d160n64 (by decide) (549/389:ℚ) 7699540162349854898558394708746230639751344195924546401038188027728584112900296521641007308977566170293167237815528304657598511146604483066628432813651415696523508410048822790695660238329472252410089306422805107565925256519559965975653244785077129401766894084554206628945755548937795508923722907997415694373737294687411537202014030137548428816116541642158017665623575241866029265011361482059980464857693890652717519075203763549721550206037801636392378614310638952415012484121191255328551113983585560025415293952827719076976705005657135455409606256848308616314577220034105469806430319078162073142549641694013704942717528942795288775152419068556766594433799316175216115192621740990028821937126450184482792306024371013957741330754407259613728012721894136714759726954644523154093841635475436803903708868553035240857575294458801873413392114703916350332142943236382213818837593826349281128846700598577365550495973968303471101928320101368633215979573565928726871816171086477995934533318922978227672706637827858984577507419007591292651288271882545998423555635172632664300892528321340191960409553188448845746781648924013815309344622598117275269632476798627805523634895347812919928521176616796045202502663407285712035075990134194217697484847000619813412945340322425591666174404642828599238168726071642457 j.val
  caps := ![cap_relativeHlawka330Band2Box0390_1,cap_relativeHlawka330Band2Box0390_5,cap_relativeHlawka330Band2Box0390_6,cap_relativeHlawka330Band2Box0390_9,cap_relativeHlawka330Band2Box0390_4,cap_relativeHlawka330Band2Box0390_7,cap_relativeHlawka330Band2Box0390_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0391_0 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3880438445312086692972647488505653452653441902443071236385208255058821638833582394345783215302663211140941633953633838397561640227329337322088431960343062097275437876653859722499936355393122122419212443082757499501211742453513778221301582144319744 (-26022858959732629266111/5822500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_1 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3875264144252966313797282278918081793004624180694675214921354440573470533630857589766250723619947727988135367070487954064216495974830054077534757072466042840785733055497373703443794205596677031055963500872542390847271544182677343165173784232177920 (-103952635389613933424319/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_2 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3880388044499870184002937811086648252129164625532696956574580996042362854696622628285236848619379884673926994473872976281864112293009068044734678888111467015363061614167754112337411262876550605260560574619835252951525255331559872990975252634382592 (-52045041924868560170097/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_3 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3880335221323034437399409959508430524193889925161280524792813242351334577928387790758290452205874943275171816031465689681613745271030168012098702490743958568677937930995246490888162569223516098482394854861225074697323245325279446367828980645716096 (-104088665360328746112069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_4 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3879562226540516414424232245017513793588111505907895653242168924665675211611056920548065246020317138471818927217611093897431910236179178380387375667989308335534465911407396159456852130763767469546372206588439730592682520345279522432549223224946946 (-52033965939702730322523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_5 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3880539246936521345993825857657425831268751375596878635488789029157099819524984454558393411230936351687353937226880432086717969865725963824444567114291415103413560249441654106156704407486682771724893453308422284923483016867788340202887402707521666 (-104094140096801812761069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_6 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3875305767249309452687807830024361327585647163994899397266437241528206297607191801568911752337816216246851578351599843788262374975368151093554923221316438498373184888438669572852130204912503191757855531928328112328533147427856970724360274339135618 (-51976876244102124997023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0391_7 : ReplayLeaf 50 7 := (decodeReplayLeaf 16 3879879530258568422699563717988404082677686201843070202082432956498138326711402656276554322514767814184573680530123198012055200280903422282667636694246462965094134464446766362709218581757715956213444265037191041321714860265471148685229965084045574 (-104076440980103671896069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0391 : ChartTree 50 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0391_0)
              (.leaf leaf_relativeHlawka330Band2Box0391_1))
            (.leaf leaf_relativeHlawka330Band2Box0391_2))
          (.leaf leaf_relativeHlawka330Band2Box0391_3))
        (.leaf leaf_relativeHlawka330Band2Box0391_4))
      (.split 2 false
        (.leaf leaf_relativeHlawka330Band2Box0391_5)
        (.leaf leaf_relativeHlawka330Band2Box0391_6)))
    (.leaf leaf_relativeHlawka330Band2Box0391_7)

private theorem support_relativeHlawka330Band2Box0391 : ∀ j, ((model_relativeHlawka330Band2Box0391.support j).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0391_0_valid : leaf_relativeHlawka330Band2Box0391_0.Valid model_relativeHlawka330Band2Box0391 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0391_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_1_valid : leaf_relativeHlawka330Band2Box0391_1.Valid model_relativeHlawka330Band2Box0391 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0391_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_2_valid : leaf_relativeHlawka330Band2Box0391_2.Valid model_relativeHlawka330Band2Box0391 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0391_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_3_valid : leaf_relativeHlawka330Band2Box0391_3.Valid model_relativeHlawka330Band2Box0391 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0391_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_4_valid : leaf_relativeHlawka330Band2Box0391_4.Valid model_relativeHlawka330Band2Box0391 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0391_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_5_valid : leaf_relativeHlawka330Band2Box0391_5.Valid model_relativeHlawka330Band2Box0391 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0391_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_6_valid : leaf_relativeHlawka330Band2Box0391_6.Valid model_relativeHlawka330Band2Box0391 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0391_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0391_7_valid : leaf_relativeHlawka330Band2Box0391_7.Valid model_relativeHlawka330Band2Box0391 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0391) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0391_7 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0391 : tree_relativeHlawka330Band2Box0391.Valid model_relativeHlawka330Band2Box0391 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0391_0_valid,leaf_relativeHlawka330Band2Box0391_1_valid⟩,leaf_relativeHlawka330Band2Box0391_2_valid⟩,leaf_relativeHlawka330Band2Box0391_3_valid⟩,leaf_relativeHlawka330Band2Box0391_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0391_5_valid,leaf_relativeHlawka330Band2Box0391_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0391_7_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0391 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(549/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0391.orders model_relativeHlawka330Band2Box0391.signs := by
    simpa only [model_relativeHlawka330Band2Box0391,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0391.orders model_relativeHlawka330Band2Box0391.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0391.orders model_relativeHlawka330Band2Box0391.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0391.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0390_1_valid
    · exact cap_relativeHlawka330Band2Box0390_5_valid
    · exact cap_relativeHlawka330Band2Box0390_6_valid
    · exact cap_relativeHlawka330Band2Box0390_9_valid
    · exact cap_relativeHlawka330Band2Box0390_4_valid
    · exact cap_relativeHlawka330Band2Box0390_7_valid
    · exact cap_relativeHlawka330Band2Box0390_8_valid
  have hExtra : model_relativeHlawka330Band2Box0391.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0391.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0391,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0391.signs i (model_relativeHlawka330Band2Box0391.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0391 p (137/40 : ℝ) (549/160:ℚ) (549/389:ℚ) supportGridRelative549d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative549d160n64,support_relativeHlawka330Band2Box0391,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0391 valid_relativeHlawka330Band2Box0391
private def cap_relativeHlawka330Band2Box0392_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(17541/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0392_6_valid : cap_relativeHlawka330Band2Box0392_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0392_6) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(751430917/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(751430917/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0392_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4988782306273/5000000000000:ℚ),(1830021/100000000:ℚ),(2733/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0392_7_valid : cap_relativeHlawka330Band2Box0392_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0392_7) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(751430917/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(751430917/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0392_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0392_8_valid : cap_relativeHlawka330Band2Box0392_8.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0392_8) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0392 : ChartReplay 64 96 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative549d160n64 (by decide) (549/389:ℚ) 5397956172978178947156756069398184345173759497724661109928407500986772584324780869386213210335513313180728305041167929324271739638100894610467261486226535815490375404162804003085281263983570589858850911877056402805009279225255241009891534378435652307531553776203737984780974095035793428057969989438380653264621560998363735511466446285134697357862069589673801860582675036781035764481277918269013409191433886183550170026153955120392987243835161280008464287668141766667770024697647044672009549425063170144391161841900571005340303865503549770344421758284422785459355710219715950724570410504812648440565729859520430239782866840932990039670787566721593940178355799407875325388840743927511934382411529634731054341064083286109156010686956504991093537987500152435472522049573419435309087274795783778902843391607161527355013820265326830817533740505872417729080890510762323357343426774256644569694198648540981529045291776410572325621006735826783814014659751913286493192088877246495864294714209049741072628780163446493748366440460967491415334229700529512888605657857319606881216628256921505557048748015182864557958634337800792569138332703346535196172434749133950202716630756643581212973593577636781101495428727773892574070092067587123007724456204930927964499722414412349387681463994272937782785061569015748317966776423957801553304839836599331826355810760496750270294859160830493811324238173684612019591304686183953088482586138487252686953239699503075474501218379120288222486290858349424910700457866314651356747291952805479019621680928863219683915361216060337159059400150621269280850977739129931130389297017945666819154607000873044267676361408049110167154844854991431742065429019982146957733204505406278356144415019242791445724888235833096619637319365547096994653753579694816809607113666561530899175691666917610340558075586080174543978081066221807002269426014055276067137971295991166221251264193210526969167555693243656320293624534932004560801153981127173257317922903143949084357207871600592485134337603324507840363236207832007619078759326627125155580468398785391960036837641880024923777461646459598318293821151446160044798750880137889074089598548997739656663059381510841857372867792582937852168466791185867667975229120246035604827854470205440006851063440529964615655404921729663307720962486944637614608917370935800771581568123315313930375008889786145175879442006799108823759547334843867929336040841843437025262250468528285812736464095950686211759623972098873294839393942740938272954081468842961699 j.val
  caps := ![cap_relativeHlawka330Band2Box0390_8,cap_relativeHlawka330Band2Box0390_6,cap_relativeHlawka330Band2Box0390_4,cap_relativeHlawka330Band2Box0390_9,cap_relativeHlawka330Band2Box0390_1,cap_relativeHlawka330Band2Box0390_5,cap_relativeHlawka330Band2Box0392_6,cap_relativeHlawka330Band2Box0392_7,cap_relativeHlawka330Band2Box0392_8,cap_relativeHlawka330Band2Box0390_7,cap_relativeHlawka330Band2Box0390_3]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0392_0 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3879631485331051431917129633453808068339390799360532664822363319894115673373260355455169295599858547880540466226797385736060744613163731653320034624899376080790857934378332818025703482039478324762305001093615442700304868189904518338398486345134336 (-104069787549690456171069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_1 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3876531405605321656556998144083883966979874967622280750241889855206117175140732776846617092544474960689411601045114344671766913647229378394358096321763452102951529194762527313160412976909563933170112086626249138198765660640725425873443105608937728 (-103986631121785300074069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_2 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3880081420023682875669222487106986331178533620557275414727052939264716112279620440905175069882530384941654589291301950705415997019095386991903832140957012003367879548025090465338199321424569696470334667829527201671951315816248461924660031161741572 (-104081859508250696084319/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_3 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3877071983619149501746258790309005731687816968512498671310140308743436912597802704903879941483720604063416911720426272410900384441454317498443438964654427808128900416580182523413151473829880536908250163531400668279496196118388355560541275182084224 (-52000564762909339148023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_4 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3880187873832226642300578704533269651397687195629316660035533870279369883885034416712851932210727953600662407276266370126257594387209502537490664766529422083680929212752149095223849535234644852896476376744593746945596842945822466395114098229096708 (-104084712216868916576171/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_5 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3880521899680223928391027141007082899881018925260745117033129020004693342673147573303481625827032865510208743906378745268719312565149474332472450311349194759699056946865418131396917706047734349835055261094800472008247301616962515461545579974865156 (-20818734979114782698393/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_6 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3877775094484778861474516071274031570219462579873684132722037262222779926652424452540069322058291286054448058327334997317388952910921729218297701968448253443902003545405785168090068536410433363570352207738075226887638037793287272655258730117542016 (-52009995412349156613023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_7 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3879538133128991839673668476430103074462390757643080023922764124270960311927555221814896707945158861695550931958354614343714416485102967812354670609773211359043760502372047599717949118276246250093130443720791404368941935050691418238811715596300545 (-104067285575178964588863/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_8 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3879963505565332991908874564330315197926997137182947275741583594864147295843142201966720795890746623307937158837557704845246933445079817982683512278439880588995253735857830514679843725651512174465452601911505760390088717495382923347973053045387521 (-20815738803505644921543/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_9 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3880497571846316375446852871835370805668123026554353309615060624772250295422281407273706654374413007710021001452839506947683141976336886767303394717210197003646356870056197740677426665508422828123436238063310734645017241202996718386810257796903042 (-104093020075299401478069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_10 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3879140578815362127174396301536160400866302697068374229880298907573054187959329007460358835168356894636723972226570837321853555713752598070852075988282762026020689153195614782630425651683693435155470798731352951117973209238570747025404968893526274 (-104056619969020509762069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_11 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3879670060836422980111242472974931707036677090616132399685751457025884831129894785159532394043416696963160723910936707348869802128836692055395652912062448749284493306461668337587449867353776464113246424373442648556889610385565020706881012449784066 (-52035410850529016898369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_12 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3880156877983886530541684881791644115777467828504150167022802046108865635760712253944605363868956545327473726789430497234420419254264316917061941825549246076510489261565964203761926786451021292199636424733987115973362569477902349770271976058368258 (-52041940141542145665369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0392_13 : ReplayLeaf 96 11 := (decodeReplayLeaf 16 3880451260402325224421246843256744896980812351385932234488708134527719430166901407355122686031435502923498547539050143350222143385499625331524174220838048419658532027128746078200886819777237024025074235450407836581351936730271525269566384276848768 (-104091778814687434200023/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0392 : ChartTree 96 11 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0392_0)
      (.leaf leaf_relativeHlawka330Band2Box0392_1))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0392_2)
              (.leaf leaf_relativeHlawka330Band2Box0392_3))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0392_4)
                (.leaf leaf_relativeHlawka330Band2Box0392_5))
              (.leaf leaf_relativeHlawka330Band2Box0392_6)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0392_7)
            (.leaf leaf_relativeHlawka330Band2Box0392_8)))
        (.leaf leaf_relativeHlawka330Band2Box0392_9))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0392_10)
            (.leaf leaf_relativeHlawka330Band2Box0392_11))
          (.leaf leaf_relativeHlawka330Band2Box0392_12))
        (.leaf leaf_relativeHlawka330Band2Box0392_13)))

private def supportIndex_relativeHlawka330Band2Box0392 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0392_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0392.support (supportIndex_relativeHlawka330Band2Box0392 0 (by decide) j)).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0392_through96 : ∀ j : Fin 32, ((model_relativeHlawka330Band2Box0392.support (supportIndex_relativeHlawka330Band2Box0392 64 (by decide) j)).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0392 : ∀ j, ((model_relativeHlawka330Band2Box0392.support j).witness).Valid supportGridRelative549d160n64 (549/389:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0392 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0392_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0392 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0392_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0392_0_valid : leaf_relativeHlawka330Band2Box0392_0.Valid model_relativeHlawka330Band2Box0392 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0392_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_1_valid : leaf_relativeHlawka330Band2Box0392_1.Valid model_relativeHlawka330Band2Box0392 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0392_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_2_valid : leaf_relativeHlawka330Band2Box0392_2.Valid model_relativeHlawka330Band2Box0392 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0392_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_3_valid : leaf_relativeHlawka330Band2Box0392_3.Valid model_relativeHlawka330Band2Box0392 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0392_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_4_valid : leaf_relativeHlawka330Band2Box0392_4.Valid model_relativeHlawka330Band2Box0392 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0392_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_5_valid : leaf_relativeHlawka330Band2Box0392_5.Valid model_relativeHlawka330Band2Box0392 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0392_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_6_valid : leaf_relativeHlawka330Band2Box0392_6.Valid model_relativeHlawka330Band2Box0392 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0392_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_7_valid : leaf_relativeHlawka330Band2Box0392_7.Valid model_relativeHlawka330Band2Box0392 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0392_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_8_valid : leaf_relativeHlawka330Band2Box0392_8.Valid model_relativeHlawka330Band2Box0392 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0392_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_9_valid : leaf_relativeHlawka330Band2Box0392_9.Valid model_relativeHlawka330Band2Box0392 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0392_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_10_valid : leaf_relativeHlawka330Band2Box0392_10.Valid model_relativeHlawka330Band2Box0392 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0392_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_11_valid : leaf_relativeHlawka330Band2Box0392_11.Valid model_relativeHlawka330Band2Box0392 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0392_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_12_valid : leaf_relativeHlawka330Band2Box0392_12.Valid model_relativeHlawka330Band2Box0392 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0392_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0392_13_valid : leaf_relativeHlawka330Band2Box0392_13.Valid model_relativeHlawka330Band2Box0392 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0392) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0392_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0392 : tree_relativeHlawka330Band2Box0392.Valid model_relativeHlawka330Band2Box0392 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0392_0_valid,leaf_relativeHlawka330Band2Box0392_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0392_2_valid,leaf_relativeHlawka330Band2Box0392_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0392_4_valid,leaf_relativeHlawka330Band2Box0392_5_valid⟩,leaf_relativeHlawka330Band2Box0392_6_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0392_7_valid,leaf_relativeHlawka330Band2Box0392_8_valid⟩⟩,leaf_relativeHlawka330Band2Box0392_9_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0392_10_valid,leaf_relativeHlawka330Band2Box0392_11_valid⟩,leaf_relativeHlawka330Band2Box0392_12_valid⟩,leaf_relativeHlawka330Band2Box0392_13_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0392 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(549/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0392.orders model_relativeHlawka330Band2Box0392.signs := by
    simpa only [model_relativeHlawka330Band2Box0392,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0392.orders model_relativeHlawka330Band2Box0392.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0392.orders model_relativeHlawka330Band2Box0392.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0392.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0390_8_valid
    · exact cap_relativeHlawka330Band2Box0390_6_valid
    · exact cap_relativeHlawka330Band2Box0390_4_valid
    · exact cap_relativeHlawka330Band2Box0390_9_valid
    · exact cap_relativeHlawka330Band2Box0390_1_valid
    · exact cap_relativeHlawka330Band2Box0390_5_valid
    · exact cap_relativeHlawka330Band2Box0392_6_valid
    · exact cap_relativeHlawka330Band2Box0392_7_valid
    · exact cap_relativeHlawka330Band2Box0392_8_valid
    · exact cap_relativeHlawka330Band2Box0390_7_valid
    · exact cap_relativeHlawka330Band2Box0390_3_valid
  have hExtra : model_relativeHlawka330Band2Box0392.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0392.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0392,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0392.signs i (model_relativeHlawka330Band2Box0392.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0392 p (137/40 : ℝ) (549/160:ℚ) (549/389:ℚ) supportGridRelative549d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative549d160n64,support_relativeHlawka330Band2Box0392,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0392 valid_relativeHlawka330Band2Box0392
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(549/160 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0390 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0391 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0392 p ha hb X h he ht

#print axioms solution
