-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g2_r11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:27:21.20514+00:00
-- url     : https://prove2.me/submissions/b423c5df-74f6-4fb0-ac17-35c9f4750001

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false


section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)


noncomputable def criticalQ : ℝ := Real.log 3/Real.log 2

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def signedMoment (q t : ℝ) : ℝ :=
  if 0≤t then t^(q-1) else -(-t)^(q-1)

theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

theorem hasDerivAt_moment {q : ℝ} (hq : 1<q) (t : ℝ) :
    HasDerivAt (moment q) (q*signedMoment q t) t := by
  have hv : q*signedMoment q t=q*|t|^(q-2)*t := by
    unfold signedMoment
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [if_neg (not_le.mpr ht),abs_of_neg ht,show q-1=q-2+1 by ring,
        Real.rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    · rw [if_pos ht.le,abs_of_pos ht,show q-1=q-2+1 by ring,Real.rpow_add_one ht.ne']
      ring
  rw [hv]
  exact hasDerivAt_abs_rpow t hq

/-- A signed linear combination of scalar power moments of affine forms. -/
noncomputable def affinePowerSum {ι : Type*} [Fintype ι] (q : ℝ) (w c u v : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*moment q (c i+u i*x+v i*y)

/-- A partial derivative divided by the common power q. -/
noncomputable def affinePowerPartial {ι : Type*} [Fintype ι] (q : ℝ) (w c u v d : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*d i*signedMoment q (c i+u i*x+v i*y)

private theorem affinePower_line_deriv {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) (x y r : ℝ) :
    HasDerivAt (fun t => affinePowerSum q w c u v (t*x) (t*y))
      (q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
           y*affinePowerPartial q w c u v v (r*x) (r*y))) r := by
  have H (i : ι) :
      HasDerivAt (fun t => w i*moment q (c i+u i*(t*x)+v i*(t*y)))
        (w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y))) r := by
    have h₁ := ((hasDerivAt_id r).mul_const x).const_mul (u i) |>.const_add (c i)
    have h₂ := ((hasDerivAt_id r).mul_const y).const_mul (v i)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,one_mul] using
      ((hasDerivAt_moment hq _).comp r (h₁.add h₂)).const_mul (w i)
  have Hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)
  have hder : (∑ i,w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y)))=
      q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
          y*affinePowerPartial q w c u v v (r*x) (r*y)) := by
    unfold affinePowerPartial
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hder] at Hsum
  exact Hsum

theorem affinePowerSum_le_midpoint {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) {rx ry lx ly x y : ℝ}
    (hlx : 0≤lx) (hly : 0≤ly) (hx : |x|≤rx) (hy : |y|≤ry)
    (gx : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v u a b|≤lx)
    (gy : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v v a b|≤ly) :
    affinePowerSum q w c u v x y≤affinePowerSum q w c u v 0 0+q*(rx*lx+ry*ly) := by
  let F (t : ℝ) := affinePowerSum q w c u v (t*x) (t*y)
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).continuousAt.continuousWithinAt)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).differentiableAt.differentiableWithinAt)
  rw [(affinePower_line_deriv hq w c u v x y t).deriv] at hder
  have hscale (z R : ℝ) (h : |z|≤R) : |t*z|≤R := by
    rw [abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)).trans_eq (one_mul _)|>.trans h
  have Hx := gx _ _ (hscale _ _ hx) (hscale _ _ hy)
  have Hy := gy _ _ (hscale _ _ hx) (hscale _ _ hy)
  have hprod (z a L R : ℝ) (hz : |z|≤R) (ha : |a|≤L) (hL : 0≤L) : z*a≤R*L := by
    calc
      z*a ≤ |z*a| := le_abs_self _
      _ = |z| * |a| := abs_mul _ _
      _ ≤ |z| * L := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ R*L := mul_le_mul_of_nonneg_right hz hL
  have H := mul_le_mul_of_nonneg_left (add_le_add (hprod _ _ _ _ hx Hx hlx)
    (hprod _ _ _ _ hy Hy hly)) (zero_lt_one.trans hq).le
  simp only [F,one_mul,zero_mul,sub_zero,div_one] at hder
  linarith only [hder,H]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

def affineArgumentInterval (c u v rx ry : ℚ) : RatInterval :=
  ⟨c - |u| * rx - |v| * ry,c + |u| * rx + |v| * ry⟩

theorem affineArgument_contains {c u v rx ry : ℚ} {a b : ℝ}
    (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
    (affineArgumentInterval c u v rx ry).Contains ((c:ℝ)+(u:ℝ)*a+(v:ℝ)*b) := by
  have A : |(u:ℝ)*a|≤|(u:ℝ)| * (rx:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have B : |(v:ℝ)*b|≤|(v:ℝ)| * (ry:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  obtain ⟨al,au⟩ := abs_le.mp A
  obtain ⟨bl,bu⟩ := abs_le.mp B
  simp only [affineArgumentInterval,RatInterval.Contains,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_abs]
  constructor <;> linarith only [al,au,bl,bu]

def affinePowerBound {ι : Type*} [Fintype ι] (w u v : ι → ℚ) (center slope : ι → RatInterval)
    (rx ry qUpper : ℚ) : ℚ :=
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  C.hi+qUpper*(rx*U.absUpper+ry*V.absUpper)

theorem affinePowerBound_sound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℚ) (center slope : ι → RatInterval) {rx ry qUpper : ℚ}
    (hqUpper : q≤(qUpper:ℝ)) (hc : ∀ i,(center i).Contains (moment q (c i:ℝ)))
    (hj : ∀ i t, (affineArgumentInterval (c i) (u i) (v i) rx ry).Contains t →
      (slope i).Contains (signedMoment q t)) {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤
      (affinePowerBound w u v center slope rx ry qUpper:ℝ) := by
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  let pp (d : ι → ℚ) (a b : ℝ) :=
    affinePowerPartial q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i)
      (fun i => d i) a b
  have H (d : ι → ℚ) (a b : ℝ) (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
      |pp d a b|≤((RatInterval.sum fun i => (slope i).scale (w i*d i)).absUpper:ℝ) := by
    have h := RatInterval.contains_sum fun i =>
      RatInterval.contains_scale (hj i _ (affineArgument_contains ha hb)) (w i*d i)
    simpa only [pp,affinePowerPartial,Rat.cast_mul] using RatInterval.abs_le_upper h
  have hmid := RatInterval.contains_sum fun i => RatInterval.contains_scale (hc i) (w i)
  have hm : affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) 0 0≤(C.hi:ℝ) := by
    simpa only [affinePowerSum,mul_zero,add_zero] using hmid.2
  have hx₀ := (abs_nonneg _).trans hx
  have hy₀ := (abs_nonneg _).trans hy
  have hxZero : |(0:ℝ)|≤(rx:ℝ) := by simpa only [abs_zero] using hx₀
  have hyZero : |(0:ℝ)|≤(ry:ℝ) := by simpa only [abs_zero] using hy₀
  have hU : (0:ℝ)≤U.absUpper := (abs_nonneg _).trans (H u 0 0 hxZero hyZero)
  have hV : (0:ℝ)≤V.absUpper := (abs_nonneg _).trans (H v 0 0 hxZero hyZero)
  apply (affinePowerSum_le_midpoint hq _ _ _ _ hU hV hx hy (H u) (H v)).trans
  unfold affinePowerBound
  push_cast
  exact add_le_add hm (mul_le_mul_of_nonneg_right hqUpper
    (add_nonneg (mul_nonneg hx₀ hU) (mul_nonneg hy₀ hV)))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft

def signedPowerInterval (t : ℚ) (b : RatInterval) : RatInterval :=
  if 0≤t then b else ⟨-b.hi,-b.lo⟩

theorem signedPowerInterval_sound {t lo hi : ℚ} {b : PowerIntervalCertificate}
    (hb : b.Valid |t| lo hi) (hlo : 0<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ)) :
    (signedPowerInterval t b.values).Contains (signedMoment q (t:ℝ)) := by
  have H := PowerIntervalCertificate.sound hb hlo hl hh
  rw [signedPowerInterval,signedMoment]
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    rw [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬ (0:ℝ)≤t := by exact_mod_cast ht
    have H' : b.values.Contains ((-(t:ℝ))^(q-1)) := by
      simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using H
    rw [if_neg ht,if_neg ht']
    simp only [RatInterval.Contains,Rat.cast_neg]
    exact ⟨neg_le_neg H'.2,neg_le_neg H'.1⟩

structure PowerRowCertificate where
  center : PowerIntervalCertificate
  left : PowerIntervalCertificate
  right : PowerIntervalCertificate

def PowerRowCertificate.slopes (b : PowerRowCertificate) (arg : RatInterval) : RatInterval :=
  ⟨(signedPowerInterval arg.lo b.left.values).lo,(signedPowerInterval arg.hi b.right.values).hi⟩

def PowerRowCertificate.Valid (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval)
    (lo hi : ℚ) : Prop :=
  b.center.Valid |c| lo hi ∧ b.left.Valid |arg.lo| (lo-1) (hi-1) ∧
    b.right.Valid |arg.hi| (lo-1) (hi-1)

instance (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval) (lo hi : ℚ) :
    Decidable (b.Valid c arg lo hi) := by
  unfold PowerRowCertificate.Valid
  infer_instance

theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
    {lo hi : ℚ} (hb : b.Valid c arg lo hi) (hlo : 1<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
      b.center.values.Contains (moment q (c:ℝ)) ∧
      ∀ t, arg.Contains t → (b.slopes arg).Contains (signedMoment q t) := by
  have H : b.center.values.Contains (|(c:ℝ)|^q) := by
    simpa only [Rat.cast_abs] using PowerIntervalCertificate.sound hb.1 (zero_lt_one.trans hlo) hl hh
  refine ⟨H,?_⟩
  intro t ht
  have hsub : 0<lo-1 := sub_pos.mpr hlo
  have hl' : ((lo-1:ℚ):ℝ)≤q-1 := by simpa using sub_le_sub_right hl 1
  have hh' : q-1≤((hi-1:ℚ):ℝ) := by simpa using sub_le_sub_right hh 1
  have hq : 1≤q := (show (1:ℝ)<lo by exact_mod_cast hlo).le.trans hl
  exact ⟨(signedPowerInterval_sound hb.2.1 hsub hl' hh').1.trans (signedMoment_mono hq ht.1),
    (signedMoment_mono hq ht.2).trans (signedPowerInterval_sound hb.2.2 hsub hl' hh').2⟩

theorem affinePowerSum_nonpos_of_certificate {ι : Type*} [Fintype ι] {q : ℝ}
    (w c u v : ι → ℚ) (certificate : ι → PowerRowCertificate) {rx ry lo hi : ℚ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (valid : ∀ i,(certificate i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)
    (total : affinePowerBound w u v (fun i => (certificate i).center.values)
      (fun i => (certificate i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)
    {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤0 := by
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h (i : ι) := PowerRowCertificate.sound (valid i) hlo hl hh
  exact (affinePowerBound_sound hq w c u v _ _ hh (fun i => (h i).1)
    (fun i => (h i).2) hx hy).trans (by exact_mod_cast total)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def logTwo : LogWitness := ⟨1,1,1⟩
private def logThree : LogWitness := ⟨3,2,1⟩

private theorem criticalQ_bounds_of_integer_logs {lo hi : ℚ}
    (hlo₀ : (0:ℚ)≤lo) (hhi₀ : (0:ℚ)≤hi)
    (hlo : lo*(logTwo.bounds.2:ℚ)≤(logThree.bounds.1:ℚ))
    (hhi : (logThree.bounds.2:ℚ)≤hi*(logTwo.bounds.1:ℚ)) :
    (lo:ℝ)≤criticalQ ∧ criticalQ≤(hi:ℝ) := by
  have h₂ := LogWitness.sound (a:=logTwo) (x:=2) (by decide +kernel)
  have h₃ := LogWitness.sound (a:=logThree) (x:=3) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h₂ h₃
  have hS : (0:ℝ)<logScale := by norm_num [logScale]
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (lo:ℝ)*(logTwo.bounds.2:ℝ)≤(logThree.bounds.1:ℝ) := by
    exact_mod_cast hlo
  have hhi' : (logThree.bounds.2:ℝ)≤(hi:ℝ)*(logTwo.bounds.1:ℝ) := by
    exact_mod_cast hhi
  unfold criticalQ
  constructor
  · refine (le_div_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤lo := by exact_mod_cast hlo₀
    exact (mul_le_mul_of_nonneg_left h₂.2 hnonneg).trans
      ((by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo' hS.le) :
        (lo:ℝ)*((logTwo.bounds.2:ℝ)/logScale)≤
          (logThree.bounds.1:ℝ)/logScale) |>.trans h₃.1
  · refine (div_le_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤hi := by exact_mod_cast hhi₀
    exact h₃.2.trans (((by simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hhi' hS.le) :
        (logThree.bounds.2:ℝ)/logScale≤
          (hi:ℝ)*((logTwo.bounds.1:ℝ)/logScale)).trans
      (mul_le_mul_of_nonneg_left h₂.1 hnonneg))

theorem criticalQ_rational_bounds :
    ((39624/25000:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((396241/250000:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem criticalQ_tight_rational_bounds :
    ((780239/492276:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((301994/190537:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

def rayPoint {R : Type*} [One R] (main : Fin 3) (x y : R) : Fin 3 → R :=
  ![![1,x,y],![x,1,y],![x,y,1]] main

private theorem rayPoint_zero {R : Type*} [One R] (x y : R) : rayPoint 0 x y=![1,x,y] := rfl
private theorem rayPoint_one {R : Type*} [One R] (x y : R) : rayPoint 1 x y=![x,1,y] := rfl
private theorem rayPoint_two {R : Type*} [One R] (x y : R) : rayPoint 2 x y=![x,y,1] := rfl

theorem ray_normalize (v : Fin 3 → ℝ) (h : v≠0) :
    ∃ (t : ℝ) (main : Fin 3) (x y : ℝ), |x|≤1 ∧ |y|≤1 ∧ v=t • rayPoint main x y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hmax (k : Fin 3) : |v k|≤|v j| := hj k (Finset.mem_univ k)
  have ht : v j≠0 := by
    intro he
    apply h
    funext k
    have H := hmax k
    rw [he,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have hratio (k : Fin 3) : |v k/v j|≤1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
    exact hmax k
  fin_cases j
  · refine ⟨v 0,0,v 1/v 0,v 2/v 0,hratio 1,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_zero,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 0≠0 from ht),mul_comm (v 0)]
  · refine ⟨v 1,1,v 0/v 1,v 2/v 1,hratio 0,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_one,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 1≠0 from ht),mul_comm (v 1)]
  · refine ⟨v 2,2,v 0/v 2,v 1/v 2,hratio 0,hratio 1,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_two,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 2≠0 from ht),mul_comm (v 2)]

def RayBudget (q : ℝ) (w : Fin 4 → ℝ) (a x : Fin 3 → ℝ) (h : ℝ) : Prop :=
  (∑ i,w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2))≤
    ∑ j,a j * moment q (x j)

private theorem signCenters_mul (t x y z : ℝ) (i : Fin 4) :
    signCenters (t*x) (t*y) (t*z) i = t*signCenters x y z i := by
  fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem RayBudget.scale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {h : ℝ}
    (H : RayBudget q w a x h) (t : ℝ) : RayBudget q w a (t • x) (t*h) := by
  have moment_mul (s : ℝ) : moment q (t*s)=|t|^q*moment q s := by
    rw [moment,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),moment]
  unfold RayBudget at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [signCenters_mul,← mul_sub,mul_div_assoc,moment_mul]
  have reorder (a b : ℝ) : a*(|t|^q*b)=|t|^q*(a*b) := by ring
  simp_rw [reorder,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)

theorem scalarBudget_of_charts {q : ℝ} {w : Fin 4 → ℝ} {a : Fin 3 → ℝ} {cap : ℝ}
    (hq : 0<q) (ha : ∀ j,0≤a j) (hs : ∑ j,a j≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h, RayBudget q w a (rayPoint main x y) h) :
    ScalarBudget q w cap := by
  refine ⟨a,ha,hs,?_⟩
  intro v
  by_cases h : v=0
  · subst v
    refine ⟨0,?_⟩
    have hc : signCenters (0:ℝ) 0 0=0 := by
      funext i
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    simp [hc,moment,Real.zero_rpow hq.ne']
  obtain ⟨t,main,x,y,hx,hy,he⟩ := ray_normalize v h
  obtain ⟨u,hu⟩ := charts main x y hx hy
  exact ⟨t*u,he.symm ▸ hu.scale t⟩

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure RayRectangle where
  horizontal : RatInterval
  vertical : RatInterval

private def RatInterval.midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
private def RatInterval.half (r : RatInterval) (right : Bool) : RatInterval :=
  if right then ⟨r.midpoint,r.hi⟩ else ⟨r.lo,r.midpoint⟩

def RayRectangle.root : RayRectangle := ⟨⟨-1,1⟩,⟨-1,1⟩⟩

def RayRectangle.half (r : RayRectangle) (vertical right : Bool) : RayRectangle :=
  if vertical then ⟨r.horizontal,r.vertical.half right⟩ else ⟨r.horizontal.half right,r.vertical⟩

private theorem RatInterval.centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-(r.midpoint:ℝ)|≤(r.radius:ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  rw [abs_le, RatInterval.radius, RatInterval.midpoint]
  push_cast
  constructor <;> linarith only [h0,h1]

private theorem RatInterval.half_covers {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    ∃ right, (r.half right).Contains x := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_or_gt x (r.midpoint:ℝ) with h | h
  · exact ⟨false,h0,h⟩
  · exact ⟨true,h.le,h1⟩

theorem RayRectangle.half_covers {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (axis : Bool) :
    ∃ side, (r.half axis side).horizontal.Contains x ∧ (r.half axis side).vertical.Contains y := by
  cases axis
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hx
    exact ⟨side,hs,hy⟩
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hy
    exact ⟨side,hx,hs⟩

structure RayProfile where
  weights : Fin 4 → ℚ
  coefficients : Fin 3 → ℚ

def RayProfile.signed (p : RayProfile) : Fin (4+3) → ℚ :=
  Fin.addCases p.weights (fun j => -p.coefficients j)

structure RayTrial where
  center : ℚ
  horizontal : ℚ
  vertical : ℚ

def rayMeasurements {R : Type*} [Field R] (x : Fin 3 → R) (h : R) : Fin (4+3) → R :=
  Fin.addCases (fun i => (signCenters (x 0) (x 1) (x 2) i-h)/2) x

private def horizontalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,1,0],![1,0,0],![1,0,0]] main
private def verticalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,0,1],![0,0,1],![0,1,0]] main

def RayTrial.midpoints (t : RayTrial) (r : RayRectangle) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (rayPoint main r.horizontal.midpoint r.vertical.midpoint) t.center
def RayTrial.first (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (horizontalRay main) t.horizontal
def RayTrial.second (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (verticalRay main) t.vertical

def RayTrial.translation (t : RayTrial) (r : RayRectangle) (x y : ℝ) : ℝ :=
  (t.center:ℝ)+(t.horizontal:ℝ)*(x-r.horizontal.midpoint)+
    (t.vertical:ℝ)*(y-r.vertical.midpoint)

private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]

structure RayLeaf where
  trial : RayTrial
  powers : Fin (4+3) → PowerRowCertificate

def RayLeaf.Valid (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Prop :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (∀ i,(leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Decidable (leaf.Valid r main lo hi profiles) := by
  unfold RayLeaf.Valid
  infer_instance

def RayLeaf.check (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Bool :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (List.finRange (4+3)).all (fun i =>
    decide ((leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)) &&
    profiles.all (fun p => decide (affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0))

private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)

inductive RayTree where
  | leaf (data : RayLeaf)
  | split (axis : Bool) (lower upper : RayTree)

def RayTree.Valid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Prop
  | .leaf data => data.Valid r main lo hi profiles
  | .split axis lower upper =>
    lower.Valid (r.half axis false) main lo hi profiles ∧ upper.Valid (r.half axis true) main lo hi profiles

instance RayTree.validDecidable (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) (tree : RayTree) :
    Decidable (tree.Valid r main lo hi profiles) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (data.Valid r main lo hi profiles))
  | .split axis lower upper =>
    @instDecidableAnd _ _ (RayTree.validDecidable (r.half axis false) main lo hi profiles lower)
      (RayTree.validDecidable (r.half axis true) main lo hi profiles upper)

def RayTree.check (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Bool
  | .leaf data => data.check r main lo hi profiles
  | .split axis lower upper =>
    lower.check (r.half axis false) main lo hi profiles && upper.check (r.half axis true) main lo hi profiles

theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht

theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CubePower (lo hi : ℚ) where
  base : ℚ
  cert : PowerIntervalCertificate
  valid : cert.Valid base lo hi


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩

structure PackedPowerRow where
  center : ℕ × ℕ
  left : ℕ × ℕ
  right : ℕ × ℕ


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_sub_bound {q x y : ℝ} (hq : 1<q) (hq' : q≤2) (hxy : x≤y) :
    signedMoment q y-signedMoment q x≤2^(2-q)*(y-x)^(q-1) := by
  have hs : 0≤q-1 := sub_nonneg.mpr hq.le
  have hs' : q-1≤1 := by linarith only [hq']
  have hxyn : 0≤y-x := sub_nonneg.mpr hxy
  have hC : (1:ℝ)≤(2:ℝ)^(2-q) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hq')
  have hconst : (y-x)^(q-1)≤(2:ℝ)^(2-q)*(y-x)^(q-1) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hxyn _) hC
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
    have H := Real.rpow_add_le_add_rpow hxyn hx hs hs'
    rw [sub_add_cancel] at H
    exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using H)).trans hconst
  by_cases hy : 0≤y
  · rw [if_neg hx,if_pos hy,sub_neg_eq_add]
    have huv : 0≤-x := neg_nonneg.mpr (le_of_not_ge hx)
    have hhalf : (0:ℝ)≤1/2 := by norm_num
    have hJ := (Real.concaveOn_rpow hs hs').2
      (show y∈Ici 0 from hy) (show -x∈Ici 0 from huv)
      hhalf hhalf (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hJ
    rw [show (1/2:ℝ)*y+1/2 * -x=(y-x)/2 by ring,
      Real.div_rpow hxyn (by norm_num)] at hJ
    have H : (2:ℝ)/2^(q-1)=2^(2-q) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      ring
    calc
      _ ≤ 2*((y-x)^(q-1)/2^(q-1)) := by linarith only [hJ]
      _ = _ := by rw [←H]; ring
  · rw [if_neg hx,if_neg hy,sub_neg_eq_add]
    have hyn : 0≤-y := neg_nonneg.mpr (le_of_not_ge hy)
    have H := Real.rpow_add_le_add_rpow hxyn hyn hs hs'
    rw [show y-x+ -y= -x by ring] at H
    exact (by linarith only [H] : -(-y)^(q-1)+(-x)^(q-1)≤(y-x)^(q-1)).trans hconst

/-- Sharp uniform Jensen-gap bound for powers between one and two. -/
theorem moment_jensen_gap {q a b θ : ℝ} (hq : 1<q) (hq' : q≤2)
    (hθ : 0≤θ) (hθ' : θ≤1) (hab : a≤b) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)
      ≤ 4*θ*(1-θ)*moment q ((b-a)/2) := by
  let L := b-a
  let m := θ*a+(1-θ)*b
  let C := θ*(1-θ)*2^(2-q)*L^q
  let f := fun t : ℝ =>
    C*t^q-θ*moment q (m-(1-θ)*L*t)-(1-θ)*moment q (m+θ*L*t)+moment q m
  have hL : 0≤L := sub_nonneg.mpr hab
  have hW : 0≤1-θ := sub_nonneg.mpr hθ'
  have hd (t : ℝ) :
      HasDerivAt f (C*(q*t^(q-1))-θ*(1-θ)*L*q*
        (signedMoment q (m+θ*L*t)-signedMoment q (m-(1-θ)*L*t))) t := by
    have h₁ : HasDerivAt (fun s : ℝ => m-(1-θ)*L*s) (-(1-θ)*L) t := by
      have H := (((hasDerivAt_id t).const_mul ((1-θ)*L)).neg).const_add m
      simpa only [id_eq,Pi.neg_apply,mul_one,sub_eq_add_neg,neg_mul] using H
    have h₂ : HasDerivAt (fun s : ℝ => m+θ*L*s) (θ*L) t := by
      simpa only [id_eq,one_mul,mul_one,add_comm] using
        (((hasDerivAt_id t).const_mul (θ*L)).add_const m)
    have hR := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hA := ((hasDerivAt_moment hq _).comp t h₁).const_mul θ
    have hB := ((hasDerivAt_moment hq _).comp t h₂).const_mul (1-θ)
    convert ((hR.sub hA).sub hB).add_const (moment q m) using 1 <;>
      first | rfl | ring
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0≤t := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have E : (m+θ*L*t)-(m-(1-θ)*L*t)=L*t := by ring
    have horder := sub_nonneg.mp (E.symm ▸ mul_nonneg hL ht')
    have H := signedMoment_sub_bound hq hq' horder
    rw [E,Real.mul_rpow hL ht'] at H
    have hfactor : 0≤θ*(1-θ)*L*q :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ hW) hL) (by linarith only [hq])
    have hPow : L*L^(q-1)=L^q := by
      by_cases hz : L=0
      · simp [hz,Real.zero_rpow (by linarith only [hq] : q≠0)]
      · rw [mul_comm,← Real.rpow_add_one hz]
        congr 1
        ring
    rw [(hd t).deriv]
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left H hfactor).trans_eq ?_)
    dsimp [C]
    calc
      _ = θ*(1-θ)*2^(2-q)*q*(L*L^(q-1))*t^(q-1) := by ring
      _ = _ := by rw [hPow]; ring
  have H := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have h0 : f 0=0 := by
    simp [f,Real.zero_rpow (by linarith only [hq] : q≠0)]
    ring
  have ha : m-(1-θ)*L=a := by dsimp [m,L]; ring
  have hb : m+θ*L=b := by dsimp [m,L]; ring
  have HC : C=4*θ*(1-θ)*moment q (L/2) := by
    dsimp only [C]
    rw [moment,abs_of_nonneg (div_nonneg hL (by norm_num)),Real.div_rpow hL (by norm_num),
      Real.rpow_sub (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ)=4 by norm_num]
    ring
  rw [h0] at H
  simp only [f,Real.one_rpow,mul_one,ha,hb] at H
  rw [← show L=b-a from rfl,←HC]
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_sub_lower {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : -B≤x) (hy : y≤B) (hxy : x≤y) :
    (q-1)*B^(q-2)*(y-x)≤signedMoment q y-signedMoment q x := by
  let C := (q-1)*B^(q-2)
  have hpositive {s t : ℝ} (hs : 0≤s) (ht : t≤B) (hst : s≤t) :
      C*(t-s)≤t^(q-1)-s^(q-1) := by
    have mono : MonotoneOn (fun z : ℝ => z^(q-1)-C*z) (Icc 0 B) := by
      have hD (z : ℝ) (hz : 0<z) :
          HasDerivAt (fun z : ℝ => z^(q-1)-C*z) ((q-1)*z^(q-2)-C) z := by
        have H := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne')).sub
          ((hasDerivAt_id z).const_mul C)
        convert H using 1 <;> first | rfl |
          simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
      refine monotoneOn_of_deriv_nonneg (f:=fun z : ℝ => z^(q-1)-C*z)
        (convex_Icc _ _) ?_ ?_ ?_
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).sub
          (continuous_const.mul continuous_id)).continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        exact (hD z hz.1).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hD z hz.1).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hq₂))
          (sub_nonneg.mpr hq.le))
    have H := mono ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
    change s^(q-1)-C*s≤t^(q-1)-C*t at H
    linarith only [H]
  unfold signedMoment
  by_cases hx₀ : 0≤x
  · rw [if_pos hx₀,if_pos (hx₀.trans hxy)]
    exact hpositive hx₀ hy hxy
  · by_cases hy₀ : 0≤y
    · rw [if_neg hx₀,if_pos hy₀,sub_neg_eq_add]
      have H := hpositive (s:=0) le_rfl hy hy₀
      have G := hpositive (s:=0) le_rfl (neg_le.mp hx) (neg_nonneg.mpr (le_of_not_ge hx₀))
      rw [Real.zero_rpow (sub_ne_zero.mpr hq.ne')] at H G
      linarith only [H,G]
    · rw [if_neg hx₀,if_neg hy₀,sub_neg_eq_add]
      have H := hpositive (neg_nonneg.mpr (le_of_not_ge hy₀)) (neg_le.mp hx) (neg_le_neg hxy)
      linarith only [H]

/-- The sum of two power moments gains the quadratic Jensen gap on a bounded interval. -/
theorem moment_jensen_gap_lower {q B a b θ : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (ha : |a|≤B) (hb : |b|≤B) (hθ : 0≤θ) (hθ₁ : θ≤1) :
    q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2≤
      θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => moment q x-C*x^2
  have hd (x : ℝ) : HasDerivAt f (q*signedMoment q x-(2*C)*x) x := by
    have H := (hasDerivAt_moment hq x).sub (((hasDerivAt_id x).pow 2).const_mul C)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Icc (-B) B)) := by
    intro x hx y hy hxy
    rw [(hd x).deriv,(hd y).deriv]
    have H := signedMoment_sub_lower hq hq₂ hB (interior_subset hx).1 (interior_subset hy).2 hxy
    have H' := mul_le_mul_of_nonneg_left H (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H']
  have HF := H.convexOn_of_deriv (convex_Icc (-B) B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 (abs_le.mp ha) (abs_le.mp hb) hθ (sub_nonneg.mpr hθ₁)
    (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change C*θ*(1-θ)*(b-a)^2≤_
  linarith only [HH,E]

theorem rpow_sub_upper {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : B≤x) (hxy : x≤y) :
    y^(q-1)-x^(q-1)≤(q-1)*B^(q-2)*(y-x) := by
  let C := (q-1)*B^(q-2)
  let f := fun x : ℝ => C*x-x^(q-1)
  have hd {z : ℝ} (hz : 0<z) : HasDerivAt f (C-(q-1)*z^(q-2)) z := by
    have H := ((hasDerivAt_id z).const_mul C).sub
      (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne'))
    convert H using 1 <;> first | rfl |
      simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
  have hm : MonotoneOn f (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici B)
      (fun x h => (hd (hB.trans_le h)).continuousAt.continuousWithinAt)
      (fun x h => (hd (hB.trans_le (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : B≤z := interior_subset hz
    rw [(hd (hB.trans_le hz')).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hz' (sub_nonpos.mpr hq₂)) (sub_nonneg.mpr hq.le))
  have H := hm hx (hx.trans hxy) hxy
  change C*x-x^(q-1)≤C*y-y^(q-1) at H
  linarith only [H]

private theorem moment_jensen_gap_upper_of_positive {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B) (ha : B≤a) (hb : B≤b)
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => C*x^2-moment q x
  have hd (x : ℝ) : HasDerivAt f ((2*C)*x-q*signedMoment q x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul C).sub (hasDerivAt_moment hq x)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Ici B)) := by
    intro x hx y hy hxy
    have h₀ : B≤x := interior_subset hx
    have h₁ : B≤y := interior_subset hy
    simp only [(hd x).deriv,(hd y).deriv,signedMoment,if_pos (hB.le.trans h₀),if_pos (hB.le.trans h₁)]
    have H := mul_le_mul_of_nonneg_left (rpow_sub_upper hq hq₂ hB h₀ hxy) (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H]
  have HF := H.convexOn_of_deriv (convex_Ici B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 ha hb hθ (sub_nonneg.mpr hθ₁) (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change _≤C*θ*(1-θ)*(b-a)^2
  linarith only [HH,E]

theorem moment_jensen_gap_upper_of_separation {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B))
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact moment_jensen_gap_upper_of_positive hq hq₂ hB ha hb hθ hθ₁
  · have H := moment_jensen_gap_upper_of_positive hq hq₂ hB (le_neg.mp ha) (le_neg.mp hb) hθ hθ₁
    have E : θ* -a+(1-θ)* -b= -(θ*a+(1-θ)*b) := by ring
    have G : (-b - -a)^2=(b-a)^2 := by ring
    simpa only [E,G,moment,abs_neg] using H


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def MomentGapBound (q a b bound : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ * moment q a + (1 - θ) * moment q b - moment q (θ*a + (1-θ)*b) ≤ bound

theorem momentGapBound_uniform {q a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hab : a ≤ b)
    (hbound : moment q ((b-a)/2) ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap hq hq₂ hθ hθ₁ hab).trans
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (by nlinarith [sq_nonneg (2*θ-1)])).trans hbound

theorem momentGapBound_separated {q B a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hB : 0 < B)
    (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hbound : q*(q-1)/8 * B^(q-2) * (b-a)^2 ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ₁).trans
  have hK : 0 ≤ q*(q-1)/2 * B^(q-2) * (b-a)^2 := by positivity
  have hθb : θ*(1-θ) ≤ 1/4 := by nlinarith [sq_nonneg (2*θ-1)]
  calc
    _ = (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (θ*(1-θ)) := by ring
    _ ≤ (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (1/4) := mul_le_mul_of_nonneg_left hθb hK
    _ = q*(q-1)/8 * B^(q-2) * (b-a)^2 := by ring
    _ ≤ bound := hbound

private theorem on_segment {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

theorem affineMomentResidual_segment {n : ℕ} {q a b x ax c error : ℝ}
    (w offset slope : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hgap : MomentGapBound q a b error) (ha : a ≤ x) (hb : x ≤ b) :
    let R := fun y => (∑ i, w i * moment q (offset i + slope i * y)) - (c + ax * moment q y)
    R x ≤ max (R a) (R b) + ax * error := by
  obtain ⟨θ,hθ,hθ₁,hx⟩ := on_segment ha hb
  have ht : 0 ≤ 1-θ := sub_nonneg.mpr hθ₁
  have hj := mul_le_mul_of_nonneg_left (hgap θ hθ hθ₁) hax
  rw [← hx] at hj
  have hsum : ∑ i, w i * moment q (offset i + slope i * x) ≤
      θ*(∑ i, w i * moment q (offset i + slope i * a)) +
      (1-θ)*(∑ i, w i * moment q (offset i + slope i * b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have H := (moment_convex hq).2 (mem_univ (offset i + slope i*a))
      (mem_univ (offset i + slope i*b)) hθ ht (by ring : θ+(1-θ)=1)
    simp only [smul_eq_mul] at H
    have he : offset i + slope i*x = θ*(offset i+slope i*a) + (1-θ)*(offset i+slope i*b) := by
      rw [hx]
      ring
    rw [← he] at H
    simpa only [mul_add, mul_left_comm (w i)] using mul_le_mul_of_nonneg_left H (hw i)
  dsimp only
  let A := (∑ i, w i * moment q (offset i + slope i * a)) - (c + ax * moment q a)
  let B := (∑ i, w i * moment q (offset i + slope i * b)) - (c + ax * moment q b)
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) hθ)
    (mul_le_mul_of_nonneg_left (le_max_right A B) ht)
  change _ ≤ max A B + _
  dsimp only [A, B] at hmax
  linarith only [hmax, hsum, hj]

theorem affineMomentResidual_rectangle {n : ℕ} {q a b c d x y k ax ay ex ey cap : ℝ}
    (w offset sx sy : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hgx : MomentGapBound q a b ex) (hgy : MomentGapBound q c d ey)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i * moment q (offset i + sx i*u + sy i*v)) -
      (k + ax * moment q u + ay * moment q v)
    R a c ≤ cap → R a d ≤ cap → R b c ≤ cap → R b d ≤ cap →
    R x y ≤ cap + ax * ex + ay * ey := by
  dsimp only
  intro hAC hAD hBC hBD
  have hY (u : ℝ) := affineMomentResidual_segment w (fun i => offset i + sx i*u) sy
    hq hw hay (c:=k+ax*moment q u) hgy hc hd
  have hA := (hY a).trans (add_le_add (max_le hAC hAD) (le_refl (ay*ey)))
  have hB := (hY b).trans (add_le_add (max_le hBC hBD) (le_refl (ay*ey)))
  have hX := affineMomentResidual_segment w (fun i => offset i + sy i*y) sx
    hq hw hax (c:=k+ay*moment q y) hgx ha hb
  dsimp only at hX
  have h (u : ℝ) : (∑ i, w i * moment q (offset i + sy i*y + sx i*u)) -
      (k+ay*moment q y+ax*moment q u) =
      (∑ i, w i * moment q (offset i + sx i*u + sy i*y)) -
      (k+ax*moment q u+ay*moment q y) := by simp only [add_right_comm]
  rw [h x, h a, h b] at hX
  exact hX.trans ((add_le_add (max_le hA hB) (le_refl (ax*ex))).trans_eq (by ring))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerChart where
  offsets : Fin 4 → ℚ
  horizontal : Fin 4 → ℚ
  vertical : Fin 4 → ℚ

structure CornerProfile where
  weight : Fin 4 → ℚ
  constant : ℚ
  horizontal : ℚ
  vertical : ℚ

def CornerProfile.Nonneg (p : CornerProfile) : Prop :=
  (∀ i, 0 ≤ p.weight i) ∧ 0 ≤ p.horizontal ∧ 0 ≤ p.vertical

instance (p : CornerProfile) : Decidable p.Nonneg := by
  unfold CornerProfile.Nonneg
  infer_instance

noncomputable def CornerChart.residual (form : CornerChart) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*x +
    (form.vertical i:ℝ)*y)) - ((p.constant:ℝ) + (p.horizontal:ℝ)*moment q x + (p.vertical:ℝ)*moment q y)

structure CornerPoint (lo hi : ℚ) where
  first : CubePower lo hi
  second : CubePower lo hi
  shifted : Fin 4 → CubePower lo hi

def CornerPoint.Matches {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) : Prop :=
  |a| = point.first.base ∧ |b| = point.second.base ∧
    ∀ i, |form.offsets i + form.horizontal i*a + form.vertical i*b| = (point.shifted i).base

instance {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) :
    Decidable (point.Matches form a b) := by
  unfold CornerPoint.Matches
  infer_instance

def CornerPoint.upper {lo hi : ℚ} (point : CornerPoint lo hi) (p : CornerProfile) : ℚ :=
  (∑ i, p.weight i * (point.shifted i).cert.values.hi) -
    (p.constant + p.horizontal * point.first.cert.values.lo + p.vertical * point.second.cert.values.lo)

theorem CubePower.contains_moment {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : |t|=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    p.cert.values.Contains (moment q (t:ℝ)) := by
  have h := PowerIntervalCertificate.sound p.valid hlo hl hh
  rwa [← hmatch, Rat.cast_abs] at h

theorem CubePower.upper_rpow {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : t=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (t:ℝ)^q ≤ (p.cert.values.hi:ℝ) := by
  rw [hmatch]
  exact (PowerIntervalCertificate.sound p.valid hlo hl hh).2

theorem CornerPoint.sound {lo hi a b : ℚ} (point : CornerPoint lo hi) (form : CornerChart)
    (p : CornerProfile) (hmatch : point.Matches form a b) (hp : p.Nonneg)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    form.residual p q (a:ℝ) (b:ℝ) ≤ (point.upper p:ℝ) := by
  have hex := (point.first.contains_moment hmatch.1 hlo hl hh).1
  have hey := (point.second.contains_moment hmatch.2.1 hlo hl hh).1
  have hsum : ∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*a +
      (form.vertical i:ℝ)*b) ≤ ∑ i, (p.weight i:ℝ) * ((point.shifted i).cert.values.hi:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := ((point.shifted i).contains_moment (hmatch.2.2 i) hlo hl hh).2
    push_cast at h
    exact mul_le_mul_of_nonneg_left h (by exact_mod_cast hp.1 i)
  unfold CornerChart.residual CornerPoint.upper
  push_cast
  refine sub_le_sub hsum (add_le_add (add_le_add (le_refl _) ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hex (by exact_mod_cast hp.2.1)
  · exact mul_le_mul_of_nonneg_left hey (by exact_mod_cast hp.2.2)

theorem momentGapBound_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (pow : CubePower lo hi) (ha : a ≤ b) (hm : |(b-a)/2| = pow.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentGapBound q (a:ℝ) (b:ℝ) pow.cert.values.hi := by
  apply momentGapBound_uniform hq hq₂ (by exact_mod_cast ha)
  have h := (pow.contains_moment hm hlo hl hh).2
  push_cast at h
  exact h

def cornerSeparatedError (hi a b powerCap : ℚ) : ℚ := hi*(hi-1)/8 * powerCap * (b-a)^2

theorem momentGapBound_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (pow : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=pow.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentGapBound q (a:ℝ) (b:ℝ) (cornerSeparatedError hi a b pow.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have hp := pow.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hp
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at hp
  apply momentGapBound_separated hq hq₂ hB' hs
  unfold cornerSeparatedError
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

def CornerCheck (form : CornerChart) (profiles : List CornerProfile) (q : ℝ) (rect : RayRectangle) : Prop :=
  ∀ x y : ℝ, rect.horizontal.Contains x → rect.vertical.Contains y →
    profiles.Forall (fun p => form.residual p q x y ≤ 0)

def CornerCellMargin {lo hi : ℚ} (p00 p01 p10 p11 : CornerPoint lo hi) (p : CornerProfile)
    (ex ey : ℚ) : ℚ :=
  max (max (p00.upper p) (p01.upper p)) (max (p10.upper p) (p11.upper p)) +
    p.horizontal * ex + p.vertical * ey

theorem cornerCheck_leaf {lo hi : ℚ} {q : ℝ} {form : CornerChart} {profiles : List CornerProfile}
    (rect : RayRectangle) (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 ≤ q)
    (p00 p01 p10 p11 : CornerPoint lo hi)
    (m00 : p00.Matches form rect.horizontal.lo rect.vertical.lo)
    (m01 : p01.Matches form rect.horizontal.lo rect.vertical.hi)
    (m10 : p10.Matches form rect.horizontal.hi rect.vertical.lo)
    (m11 : p11.Matches form rect.horizontal.hi rect.vertical.hi)
    {ex ey : ℚ} (hgx : MomentGapBound q rect.horizontal.lo rect.horizontal.hi ex)
    (hgy : MomentGapBound q rect.vertical.lo rect.vertical.hi ey)
    (hp : profiles.Forall (fun p => p.Nonneg))
    (hm : profiles.Forall (fun p => CornerCellMargin p00 p01 p10 p11 p ex ey ≤ 0)) :
    CornerCheck form profiles q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have b00 := p00.sound form p m00 hn hlo hl hh
  have b01 := p01.sound form p m01 hn hlo hl hh
  have b10 := p10.sound form p m10 hn hlo hl hh
  have b11 := p11.sound form p m11 hn hlo hl hh
  let cap := max (max (p00.upper p:ℝ) (p01.upper p:ℝ)) (max (p10.upper p:ℝ) (p11.upper p:ℝ))
  have margin : (CornerCellMargin p00 p01 p10 p11 p ex ey:ℝ) ≤ 0 := by
    exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem
  unfold CornerCellMargin at margin
  push_cast at margin
  have hc := affineMomentResidual_rectangle (fun i => (p.weight i:ℝ)) (fun i => (form.offsets i:ℝ))
    (fun i => (form.horizontal i:ℝ)) (fun i => (form.vertical i:ℝ)) hq
    (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hgx hgy hx.1 hx.2 hy.1 hy.2 (k:=(p.constant:ℝ))
    (b00.trans ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b01.trans ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b10.trans ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ cap))
    (b11.trans ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ cap))
  exact hc.trans margin

theorem cornerCheck_split {form : CornerChart} {profiles : List CornerProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : CornerCheck form profiles q (rect.half axis false))
    (h1 : CornerCheck form profiles q (rect.half axis true)) : CornerCheck form profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'

theorem momentGapBound_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (hlo : r.lo=a) (hhi : r.hi=b) (h : MomentGapBound q (a:ℝ) (b:ℝ) bound) :
    MomentGapBound q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [hlo,hhi]

def chartHorizontal (main : Fin 3) : Fin 3 := ![1,0,0] main
def chartVertical (main : Fin 3) : Fin 3 := ![2,2,1] main

def cornerChartOf (main : Fin 3) (shift : Fin 3 → ℚ) : CornerChart :=
  let signs : Fin 4 → Fin 3 → ℚ := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
  let entry k i := (signs i k - shift k)/2
  ⟨entry main, entry (chartHorizontal main), entry (chartVertical main)⟩

def cornerProfileOf (main : Fin 3) (w : Fin 4 → ℚ) (a : Fin 3 → ℚ) : CornerProfile :=
  ⟨w,a main,a (chartHorizontal main),a (chartVertical main)⟩

noncomputable def cornerShift (main : Fin 3) (shift : Fin 3 → ℚ) (x y : ℝ) : ℝ :=
  (shift main:ℝ)+(shift (chartHorizontal main):ℝ)*x+(shift (chartVertical main):ℝ)*y

theorem rayBudget_of_corner {main : Fin 3} {shift : Fin 3 → ℚ} {w : Fin 4 → ℚ} {a : Fin 3 → ℚ}
    {q x y : ℝ} (h : (cornerChartOf main shift).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y) (cornerShift main shift x y) := by
  have hx (i : Fin 4) :
      ((cornerChartOf main shift).offsets i:ℝ) + ((cornerChartOf main shift).horizontal i:ℝ)*x +
        ((cornerChartOf main shift).vertical i:ℝ)*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i -
        cornerShift main shift x y)/2 := by
    fin_cases main <;> fin_cases i <;> simp [cornerChartOf, cornerShift, chartHorizontal, chartVertical,
      signCenters, rayPoint, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ, chartHorizontal, chartVertical, rayPoint, moment,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  unfold CornerChart.residual at h
  simp_rw [hx] at h
  have H := sub_nonpos.mp h
  change _ ≤ (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y at H
  rwa [hy] at H


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def blendCap (a b c : ℚ) : ℚ :=
  if c ≤ |a-b| then max a b else b+(a-b+c)^2/(4*c)

private theorem blend_le_max {a b c θ : ℝ} (hc : c ≤ |a-b|)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*a+(1-θ)*b+c*θ*(1-θ) ≤ max a b := by
  have hθc := sub_nonneg.mpr hθ'
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hc
    rw [max_eq_left h]
    have h₀ := (mul_le_mul_of_nonneg_right hc hθ).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr h) hθ')
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθc (sub_nonpos.mpr h₀)
    nlinarith only [h₁]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hc
    rw [max_eq_right h]
    have hab : 0 ≤ -(a-b) := neg_nonneg.mpr (sub_nonpos.mpr h)
    have h₀ := (mul_le_mul_of_nonneg_right hc hθc).trans
      (mul_le_of_le_one_right hab (by linarith only [hθ]))
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.mpr h₀)
    nlinarith only [h₁]

theorem blendCap_sound (a b c : ℚ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) ≤ (blendCap a b c:ℝ) := by
  unfold blendCap
  split
  · rename_i h
    push_cast
    exact blend_le_max (by exact_mod_cast h) hθ hθ'
  · rename_i h
    push_cast
    have hc : |(a:ℝ)-(b:ℝ)| < (c:ℝ) := by exact_mod_cast lt_of_not_ge h
    have hC : 0 < 4*(c:ℝ) := mul_pos (by norm_num) ((abs_nonneg _).trans_lt hc)
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ hC).2
    nlinarith only [sq_nonneg (2*(c:ℝ)*θ-((a:ℝ)-(b:ℝ)+(c:ℝ)))]

theorem exists_blend {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

def MomentBlendGap (q a b cap : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) ≤ cap*θ*(1-θ)

theorem momentBlendGap_uniform {q a b cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hab : a ≤ b) (hcap : 4*moment q ((b-a)/2) ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap hq hq₂ hθ hθ' hab
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem momentBlendGap_separated {q a b B cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hB : 0 < B) (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hcap : q*(q-1)/2*B^(q-2)*(b-a)^2 ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ'
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem affineMomentResidual_blend {n : ℕ} {q a b ax k upper : ℝ}
    (w offset slope radius curvature : Fin n → ℝ) (hq : 1 < q) (hq₂ : q ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hr : ∀ i, 0 < radius i)
    (ha : ∀ i, |offset i+slope i*a| ≤ radius i)
    (hb : ∀ i, |offset i+slope i*b| ≤ radius i)
    (hcurv : ∀ i, curvature i ≤ q*(q-1)/2*(radius i)^(q-2)*(slope i*(b-a))^2)
    (hgap : MomentBlendGap q a b upper) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let R := fun t => (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t)
    R (θ*a+(1-θ)*b) ≤ θ*R a+(1-θ)*R b+
      (ax*upper-∑ i, w i*curvature i)*θ*(1-θ) := by
  let t := θ*a+(1-θ)*b
  have hθc := sub_nonneg.mpr hθ'
  have hR (i : Fin n) : curvature i*θ*(1-θ) ≤
      θ*moment q (offset i+slope i*a)+(1-θ)*moment q (offset i+slope i*b)-
        moment q (offset i+slope i*t) := by
    have H := moment_jensen_gap_lower hq hq₂ (hr i) (ha i) (hb i) hθ hθ'
    have h₀ : θ*(offset i+slope i*a)+(1-θ)*(offset i+slope i*b) = offset i+slope i*t := by
      dsimp [t]
      ring
    have h₁ : offset i+slope i*b-(offset i+slope i*a) = slope i*(b-a) := by ring
    rw [h₀,h₁] at H
    nlinarith only [H, mul_le_mul_of_nonneg_right (hcurv i) (mul_nonneg hθ hθc)]
  have hL (i : Fin n) : w i*moment q (offset i+slope i*t) ≤
      θ*(w i*moment q (offset i+slope i*a))+(1-θ)*(w i*moment q (offset i+slope i*b))-
        w i*curvature i*θ*(1-θ) := by
    have H := mul_le_mul_of_nonneg_left (hR i) (hw i)
    nlinarith only [H]
  have hS := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hL i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hS
  have hG := mul_le_mul_of_nonneg_left (hgap θ hθ hθ') hax
  change _ ≤ _ at hG
  change (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t) ≤ _
  nlinarith only [hS,hG]

private theorem blendCap_bound {x A B θ : ℝ} {a b c : ℚ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : A ≤ a) (hb : B ≤ b)
    (hx : x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ)) : x ≤ (blendCap a b c:ℝ) := by
  calc
    x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ) := hx
    _ ≤ θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) := by gcongr
    _ ≤ _ := blendCap_sound a b c hθ hθ'

theorem abs_biaffine_rectangle_le {a b c d x y offset sx sy t bound : ℝ}
    (h00 : |offset+sx*a+sy*c+t*a*c| ≤ bound) (h01 : |offset+sx*a+sy*d+t*a*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c+t*b*c| ≤ bound) (h11 : |offset+sx*b+sy*d+t*b*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y+t*x*y| ≤ bound := by
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend hxa hxb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hyc hyd
  have mix {A B t : ℝ} (h₀ : |A| ≤ bound) (h₁ : |B| ≤ bound)
      (ht : 0 ≤ t) (ht' : t ≤ 1) : |t*A+(1-t)*B| ≤ bound := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
    have H := add_le_add (mul_le_mul_of_nonneg_left h₀ ht)
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'))
    linarith only [H]
  have hY (z : ℝ) (hzc : |offset+sx*z+sy*c+t*z*c| ≤ bound)
      (hzd : |offset+sx*z+sy*d+t*z*d| ≤ bound) : |offset+sx*z+sy*y+t*z*y| ≤ bound := by
    rw [ey,show offset+sx*z+sy*(η*c+(1-η)*d)+t*z*(η*c+(1-η)*d) =
      η*(offset+sx*z+sy*c+t*z*c)+(1-η)*(offset+sx*z+sy*d+t*z*d) by ring]
    exact mix hzc hzd hη hη'
  rw [ex,show offset+sx*(θ*a+(1-θ)*b)+sy*y+t*(θ*a+(1-θ)*b)*y =
    θ*(offset+sx*a+sy*y+t*a*y)+(1-θ)*(offset+sx*b+sy*y+t*b*y) by ring]
  exact mix (hY a h00 h01) (hY b h10 h11) hθ hθ'

theorem abs_affine_rectangle_le {a b c d x y offset sx sy bound : ℝ}
    (h00 : |offset+sx*a+sy*c| ≤ bound) (h01 : |offset+sx*a+sy*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c| ≤ bound) (h11 : |offset+sx*b+sy*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y| ≤ bound := by
  simpa only [zero_mul,add_zero] using abs_biaffine_rectangle_le (t:=0)
    (by simpa only [zero_mul,add_zero] using h00) (by simpa only [zero_mul,add_zero] using h01)
    (by simpa only [zero_mul,add_zero] using h10) (by simpa only [zero_mul,add_zero] using h11)
    hxa hxb hyc hyd

theorem biaffineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy cross radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v+cross i*u*v| ≤ radius i)
    (hLowerX : ∀ i v, c ≤ v → v ≤ d →
      lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*((sx i+cross i*v)*(b-a))^2)
    (hLowerY : ∀ i u, a ≤ u → u ≤ b →
      lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*((sy i+cross i*u)*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
      (k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
    (k+ax*moment q u+ay*moment q v)
  dsimp only
  intro H00 H01 H10 H11
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend ha hb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hc hd
  have hX (v : ℝ) (hv₀ : c ≤ v) (hv₁ : v ≤ d) :
      R x v ≤ θ*R a v+(1-θ)*R b v+(cx:ℝ)*θ*(1-θ) := by
    rw [hcx,ex]
    have e (i : Fin n) (t : ℝ) : offset i+sy i*v+(sx i+cross i*v)*t =
        offset i+sx i*t+sy i*v+cross i*t*v := by ring
    have H := affineMomentResidual_blend (k:=k+ay*moment q v) w (fun i => offset i+sy i*v)
      (fun i => sx i+cross i*v) radius lowerX
      hq hq₂ hw hax hr (fun i => by rw [e]; exact hR i a v le_rfl (ha.trans hb) hv₀ hv₁)
      (fun i => by rw [e]; exact hR i b v (ha.trans hb) le_rfl hv₀ hv₁)
      (fun i => hLowerX i v hv₀ hv₁) hUpperX hθ hθ'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sy i*v+(sx i+cross i*v)*t))-
        (k+ay*moment q v+ax*moment q t) = R t v := by
      unfold R
      simp_rw [e]
      ring
    dsimp only at H
    simpa only [eR] using H
  have hY (u : ℝ) (hu₀ : a ≤ u) (hu₁ : u ≤ b) :
      R u y ≤ η*R u c+(1-η)*R u d+(cy:ℝ)*η*(1-η) := by
    rw [hcy,ey]
    have e (i : Fin n) (t : ℝ) : offset i+sx i*u+(sy i+cross i*u)*t =
        offset i+sx i*u+sy i*t+cross i*u*t := by ring
    have H := affineMomentResidual_blend (k:=k+ax*moment q u) w (fun i => offset i+sx i*u)
      (fun i => sy i+cross i*u) radius lowerY
      hq hq₂ hw hay hr (fun i => by rw [e]; exact hR i u c hu₀ hu₁ le_rfl (hc.trans hd))
      (fun i => by rw [e]; exact hR i u d hu₀ hu₁ (hc.trans hd) le_rfl)
      (fun i => hLowerY i u hu₀ hu₁) hUpperY hη hη'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sx i*u+(sy i+cross i*u)*t))-
        (k+ax*moment q u+ay*moment q t) = R u t := by
      unfold R
      simp_rw [e]
    dsimp only at H
    simpa only [eR] using H
  push_cast
  apply le_min
  · exact blendCap_bound hθ hθ'
      (blendCap_bound hη hη' H00 H01 (hY a le_rfl (ha.trans hb)))
      (blendCap_bound hη hη' H10 H11 (hY b (ha.trans hb) le_rfl)) (hX y hc hd)
  · exact blendCap_bound hη hη'
      (blendCap_bound hθ hθ' H00 H10 (hX c le_rfl (hc.trans hd)))
      (blendCap_bound hθ hθ' H01 H11 (hX d (hc.trans hd) le_rfl)) (hY x ha hb)

theorem affineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v| ≤ radius i)
    (hLowerX : ∀ i, lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*(sx i*(b-a))^2)
    (hLowerY : ∀ i, lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*(sy i*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v))-(k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  simpa only [zero_mul,add_zero] using biaffineMomentResidual_rectangle_blend
    (p00:=p00) (p01:=p01) (p10:=p10) (p11:=p11) (k:=k)
    w offset sx sy (fun _ => 0) radius lowerX lowerY hq hq₂ hw hax hay hr
    (fun i u v h₁ h₂ h₃ h₄ => by simpa only [zero_mul,add_zero] using hR i u v h₁ h₂ h₃ h₄)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerX i)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerY i)
    hUpperX hUpperY hcx hcy ha hb hc hd


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem momentBlendGap_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (p : CubePower lo hi) (hab : a ≤ b) (hm : |(b-a)/2| = p.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentBlendGap q (a:ℝ) (b:ℝ) (4*p.cert.values.hi:ℚ) := by
  apply momentBlendGap_uniform hq hq₂ (by exact_mod_cast hab)
  have H := (p.contains_moment hm hlo hl hh).2
  push_cast at H ⊢
  linarith only [H]

def cornerBlendUpper (hi a b v : ℚ) : ℚ := hi*(hi-1)/2*v*(b-a)^2

theorem momentBlendGap_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (p : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=p.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentBlendGap q (a:ℝ) (b:ℝ) (cornerBlendUpper hi a b p.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have H := p.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at H
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at H
  apply momentBlendGap_separated hq hq₂ hB' hs
  unfold cornerBlendUpper
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

theorem momentBlendGap_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (ha : r.lo=a) (hb : r.hi=b) (h : MomentBlendGap q (a:ℝ) (b:ℝ) bound) :
    MomentBlendGap q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [ha,hb]

def cornerBlendLower {lo hi : ℚ} (p : CubePower (2-hi) (2-lo)) (a b slope : ℚ) : ℚ :=
  lo*(lo-1)/2*p.cert.values.lo*(slope*(b-a))^2

theorem cornerBlendLower_sound {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*((s:ℝ)*(b-a))^2 := by
  have hbase' : 0 < (p.base:ℝ) := by exact_mod_cast hbase
  have hb : 0 < (1/(p.base:ℝ)) := by positivity
  have hP := (PowerIntervalCertificate.sound p.valid (sub_pos.mpr hhi) (q:=2-q)
    (by push_cast; linarith) (by push_cast; linarith)).1
  rw [show q-2 = -(2-q) by ring, Real.rpow_neg hb.le,one_div, Real.inv_rpow hbase'.le, inv_inv]
  unfold cornerBlendLower
  push_cast
  have hlo₁ : (1:ℝ) ≤ lo := by exact_mod_cast hlo
  have hlo₀ : 0 ≤ (lo:ℝ) := zero_le_one.trans hlo₁
  have hq₀ : 0 ≤ q := hlo₀.trans hl
  calc
    _ ≤ (lo:ℝ)*((lo:ℝ)-1)/2*(p.base:ℝ)^(2-q)*((s:ℝ)*((b:ℝ)-(a:ℝ)))^2 := by gcongr
    _ ≤ _ := by gcongr

def CornerBlendRadii.Valid {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo))
    (f : CornerChart) (r : RayRectangle) : Prop :=
  ∀ i, 0 < (p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.hi| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.hi| ≤ 1/(p i).base

instance {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo)) (f : CornerChart) (r : RayRectangle) :
    Decidable (CornerBlendRadii.Valid p f r) := by
  unfold CornerBlendRadii.Valid
  infer_instance

def cornerSharpMargin {lo hi : ℚ} (f : CornerChart) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem cornerCheck_sharp {lo hi : ℚ} {q : ℝ} {f : CornerChart} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches f r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches f r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches f r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches f r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : CornerBlendRadii.Valid rad f r)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => cornerSharpMargin f r c00 c01 c10 c11 rad gx gy p ≤ 0)) :
    CornerCheck f ps q r := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hR (i : Fin 4) (u v : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ))
      (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.offsets i:ℝ)+(f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v| ≤ 1/(rad i).base := by
    obtain ⟨_,h00,h01,h10,h11⟩ := hr i
    exact abs_affine_rectangle_le (by exact_mod_cast h00) (by exact_mod_cast h01)
      (by exact_mod_cast h10) (by exact_mod_cast h11) hu₀ hu₁ hv₀ hv₁
  have H := affineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.offsets i:ℝ)) (fun i => (f.horizontal i:ℝ)) (fun i => (f.vertical i:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad hR (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (c00.sound f p m00 hn hpos hl hh) (c01.sound f p m01 hn hpos hl hh)
    (c10.sound f p m10 hn hpos hl hh) (c11.sound f p m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerBilinear where
  affine : CornerChart
  mixed : ℚ

def CornerBilinear.at (f : CornerBilinear) (x y : ℚ) : CornerChart :=
  ⟨fun i => f.affine.offsets i+f.mixed*x*y, f.affine.horizontal, f.affine.vertical⟩

noncomputable def CornerBilinear.residual (f : CornerBilinear) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ)*moment q ((f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+
    (f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y))-
    ((p.constant:ℝ)+(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y)

theorem CornerBilinear.residual_at (f : CornerBilinear) (p : CornerProfile) (q : ℝ) (x y : ℚ) :
    (f.at x y).residual p q (x:ℝ) (y:ℝ) = f.residual p q x y := by
  unfold CornerChart.residual CornerBilinear.residual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [CornerBilinear.at]
  push_cast
  congr 2 <;> ring

def segmentMinAbs (u v : ℚ) : ℚ :=
  if 0≤u ∧ 0≤v then min u v else if u≤0 ∧ v≤0 then min (-u) (-v) else 0

theorem segmentMinAbs_nonneg (u v : ℚ) : 0≤segmentMinAbs u v := by
  unfold segmentMinAbs
  split
  · rename_i h
    exact le_min h.1 h.2
  · split
    · rename_i h
      exact le_min (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)
    · exact le_rfl

theorem segmentMinAbs_le {a b u v : ℚ} {z : ℝ} (ha : (a:ℝ)≤z) (hb : z≤(b:ℝ)) :
    (segmentMinAbs (u+v*a) (u+v*b):ℝ) ≤ |(u:ℝ)+(v:ℝ)*z| := by
  obtain ⟨θ,hθ,hθ',hZ⟩ := exists_blend ha hb
  have hP : 0≤1-θ := sub_nonneg.mpr hθ'
  have E : (u:ℝ)+(v:ℝ)*z = θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b) := by rw [hZ]; ring
  rw [E]
  unfold segmentMinAbs
  split
  · rename_i h
    push_cast
    refine le_trans ?_ (le_abs_self _)
    have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hθ)
      (mul_le_mul_of_nonneg_left (min_le_right ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hP)
    nlinarith only [H]
  · split
    · push_cast
      refine le_trans ?_ (neg_le_abs _)
      have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hP)
      nlinarith only [H]
    · exact_mod_cast abs_nonneg (θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b))

def CornerBilinear.radiiValid {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) : Prop :=
  let inside := fun (x y : ℚ) i =>
    |(f.at x y).offsets i+f.affine.horizontal i*x+f.affine.vertical i*y| ≤ 1/(rad i).base
  ∀ i, 0 < (rad i).base ∧ inside r.horizontal.lo r.vertical.lo i ∧
    inside r.horizontal.lo r.vertical.hi i ∧ inside r.horizontal.hi r.vertical.lo i ∧ inside r.horizontal.hi r.vertical.hi i

instance {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle) (rad : Fin 4 → CubePower (2-hi) (2-lo)) :
    Decidable (f.radiiValid r rad) := by
  unfold CornerBilinear.radiiValid
  infer_instance

theorem CornerBilinear.radiiValid_sound {lo hi : ℚ} {f : CornerBilinear} {r : RayRectangle}
    {rad : Fin 4 → CubePower (2-hi) (2-lo)} (H : f.radiiValid r rad) (i : Fin 4) {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+(f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y| ≤ 1/(rad i).base := by
  obtain ⟨_,h00,h01,h10,h11⟩ := H i
  simp only [CornerBilinear.at] at h00 h01 h10 h11
  have rearrange (a b : ℚ) (h : |f.affine.offsets i+f.mixed*a*b+f.affine.horizontal i*a+
      f.affine.vertical i*b| ≤ 1/(rad i).base) :
      |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b| ≤ 1/(rad i).base := by
    rw [show (f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b =
      (f.affine.offsets i:ℝ)+(f.mixed:ℝ)*a*b+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b by ring]
    exact_mod_cast h
  exact abs_biaffine_rectangle_le (rearrange _ _ h00) (rearrange _ _ h01)
    (rearrange _ _ h10) (rearrange _ _ h11) hx.1 hx.2 hy.1 hy.2

def CornerBilinear.horizontalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.horizontal i+f.mixed*r.vertical.lo) (f.affine.horizontal i+f.mixed*r.vertical.hi)

def CornerBilinear.verticalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.vertical i+f.mixed*r.horizontal.lo) (f.affine.vertical i+f.mixed*r.horizontal.hi)

theorem cornerBlendLower_of_abs {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q t : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (ht : |(s:ℝ)|≤|t|) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*(t*(b-a))^2 := by
  refine (cornerBlendLower_sound p hbase hlo hhi hl hh).trans ?_
  have h : 1 ≤ q := (show (1:ℝ) ≤ lo by exact_mod_cast hlo).trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (sq_nonneg _)

def CornerBilinear.margin {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem CornerBilinear.check {lo hi : ℚ} {q : ℝ} {f : CornerBilinear} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches (f.at r.horizontal.lo r.vertical.lo) r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches (f.at r.horizontal.lo r.vertical.hi) r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches (f.at r.horizontal.hi r.vertical.lo) r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches (f.at r.horizontal.hi r.vertical.hi) r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : f.radiiValid r rad)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => f.margin r c00 c01 c10 c11 rad gx gy p ≤ 0))
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ps.Forall (fun p => f.residual p q x y ≤ 0) := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hrX (i : Fin 4) (v : ℝ) (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.horizontalMin r i:ℝ)| ≤ |(f.affine.horizontal i:ℝ)+(f.mixed:ℝ)*v| := by
    unfold CornerBilinear.horizontalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hv₀ hv₁
  have hrY (i : Fin 4) (u : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ)) :
      |(f.verticalMin r i:ℝ)| ≤ |(f.affine.vertical i:ℝ)+(f.mixed:ℝ)*u| := by
    unfold CornerBilinear.verticalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hu₀ hu₁
  have H := biaffineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.affine.offsets i:ℝ))
    (fun i => (f.affine.horizontal i:ℝ)) (fun i => (f.affine.vertical i:ℝ)) (fun _ => (f.mixed:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad (fun i _ _ ha hb hc hd => CornerBilinear.radiiValid_sound hr i ⟨ha,hb⟩ ⟨hc,hd⟩)
    (fun i v ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrX i v ha hb))
    (fun i u ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrY i u ha hb))
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (by simpa only [f.residual_at,CornerBilinear.residual] using c00.sound _ _ m00 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c01.sound _ _ m01 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c10.sound _ _ m10 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c11.sound _ _ m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)

def cornerBilinearOf (main : Fin 3) (shift : Fin 3 → ℚ) (cross : ℚ) : CornerBilinear :=
  ⟨cornerChartOf main shift,-cross/2⟩

theorem rayBudget_of_bilinear_corner {main : Fin 3} {shift : Fin 3 → ℚ} {cross : ℚ}
    {w : Fin 4 → ℚ} {a : Fin 3 → ℚ} {q x y : ℝ}
    (h : (cornerBilinearOf main shift cross).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y)
      (cornerShift main shift x y+(cross:ℝ)*x*y) := by
  let f := cornerChartOf main shift
  have hx (i : Fin 4) : (f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+((-cross/2:ℚ):ℝ)*x*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i-
        (cornerShift main shift x y+(cross:ℝ)*x*y))/2 := by
    fin_cases main <;> fin_cases i <;> simp [f,cornerChartOf,cornerShift,chartHorizontal,chartVertical,
      signCenters,rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ,chartHorizontal,chartVertical,rayPoint,moment,
      Matrix.cons_val_two] <;> ring
  change (∑ i,(w i:ℝ)*moment q ((f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+
    ((-cross/2:ℚ):ℝ)*x*y))-((a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y) ≤ 0 at h
  simp_rw [hx] at h
  rw [hy] at h
  exact sub_nonpos.mp h

def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

theorem adaptiveCornerCheck_of_bilinear {main : Fin 3} {profiles : List RayProfile}
    {q : ℝ} {r : RayRectangle} {shift : Fin 3 → ℚ} {cross : ℚ}
    (valid : ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
      (profiles.map (fun p => cornerProfileOf main p.weights p.coefficients)).Forall
        (fun p => (cornerBilinearOf main shift cross).residual p q x y ≤ 0)) :
    AdaptiveCornerCheck main profiles q r := by
  intro x y hx hy
  refine ⟨cornerShift main shift x y+(cross:ℝ)*x*y,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hmem
  have hm : cornerProfileOf main p.weights p.coefficients ∈
      profiles.map (fun p => cornerProfileOf main p.weights p.coefficients) := List.mem_map_of_mem hmem
  have h := List.forall_iff_forall_mem.mp (valid x y hx hy) _ hm
  exact rayBudget_of_bilinear_corner h

theorem adaptiveCornerCheck_split {main : Fin 3} {profiles : List RayProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : AdaptiveCornerCheck main profiles q (rect.half axis false))
    (h1 : AdaptiveCornerCheck main profiles q (rect.half axis true)) :
    AdaptiveCornerCheck main profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RayProfile.omittedBeta (p : RayProfile) (j : Fin 3) : ℚ :=
  (p.coefficients j-p.weights (![2,1,0] j))/p.weights 3

def RayProfile.OmittedCoherent (p : RayProfile) : Prop :=
  0 ≤ p.weights 3 ∧ ∀ j,
    p.coefficients j = p.weights (![2,1,0] j)+p.weights 3*p.omittedBeta j

instance (p : RayProfile) : Decidable p.OmittedCoherent := by
  unfold RayProfile.OmittedCoherent
  infer_instance

def omittedCornerArgs {R : Type*} [Sub R] (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0,x 1,x 2,x 2-x 0-x 1]

def omittedCornerCenter (r : RayRectangle) (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (rayPoint main ((r.horizontal.lo+r.horizontal.hi)/2) ((r.vertical.lo+r.vertical.hi)/2))

def omittedCornerX (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,1,0],![1,0,0],![1,0,0]] main)

def omittedCornerY (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,0,1],![0,0,1],![0,1,0]] main)

def RayProfile.omittedWeights (p : RayProfile) : Fin 4 → ℚ :=
  ![-p.omittedBeta 0,-p.omittedBeta 1,-p.omittedBeta 2,1]

def omittedCornerPowerRows (r : RayRectangle) (main : Fin 3)
    (data : Fin 4 → PackedPowerRow) (i : Fin 4) : PowerRowCertificate :=
  let c := omittedCornerCenter r main i
  let range := affineArgumentInterval c (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius
  ⟨powerIntervalFromScaled |c| (data i).center,
    powerIntervalFromScaled |range.lo| (data i).left,
    powerIntervalFromScaled |range.hi| (data i).right⟩

def OmittedCornerValid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (data : Fin 4 → PackedPowerRow) (profiles : List RayProfile) : Prop :=
  let c := omittedCornerCenter r main
  let u := omittedCornerX main
  let v := omittedCornerY main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  let powers := omittedCornerPowerRows r main data
  (∀ i,(powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => p.weights 3 = 0 ∨
      affinePowerBound p.omittedWeights u v (fun i => (powers i).center.values)
        (fun i => (powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (data : Fin 4 → PackedPowerRow)
    (profiles : List RayProfile) : Decidable (OmittedCornerValid r main lo hi data profiles) := by
  unfold OmittedCornerValid
  infer_instance

theorem omittedCornerArgs_affine (r : RayRectangle) (main : Fin 3) (x y : ℝ) (i : Fin 4) :
    omittedCornerArgs (rayPoint main x y) i =
      (omittedCornerCenter r main i:ℝ)+(omittedCornerX main i:ℝ)*
        (x-((r.horizontal.lo+r.horizontal.hi)/2:ℚ))+(omittedCornerY main i:ℝ)*
        (y-((r.vertical.lo+r.vertical.hi)/2:ℚ)) := by
  fin_cases main <;> fin_cases i <;> simp [omittedCornerCenter,omittedCornerX,omittedCornerY,
    omittedCornerArgs, rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem omittedCorner_budget {q : ℝ} {p : RayProfile} (hp : p.OmittedCoherent)
    (x : Fin 3 → ℝ) (h : p.weights 3 = 0 ∨
      moment q (x 2-x 0-x 1) - (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)) ≤ 0) :
    RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      x (x 0+x 1-x 2) := by
  have hRow (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2))/2 =
      (![x 2,-x 1,-x 0,x 2-x 0-x 1] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hCoeffs (j : Fin 3) : (p.coefficients j:ℝ) =
      (p.weights (![2,1,0] j):ℝ)+(p.weights 3:ℝ)*(p.omittedBeta j:ℝ) := by
    exact_mod_cast hp.2 j
  have hE : (p.weights 3:ℝ)*(moment q (x 2-x 0-x 1)-
      (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)))≤0 := by
    rcases h with h₀ | h₁
    · simp [h₀]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.1) h₁
  unfold RayBudget
  simp_rw [hRow,hCoeffs]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hE
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,moment_even] at ⊢
  nlinarith only [hE]

theorem omittedCorner_centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-((r.lo+r.hi)/2:ℚ)| ≤ (r.radius:ℝ) := by
  unfold RatInterval.radius
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem adaptiveCornerCheck_omitted {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {lo hi : ℚ} {q : ℝ} (data : Fin 4 → PackedPowerRow) (hlo : 1<lo)
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hm : ps.Forall RayProfile.OmittedCoherent)
    (H : OmittedCornerValid r main lo hi data ps) : AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let R := rayPoint main x y
  refine ⟨R 0+R 1-R 2,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  obtain ⟨valid,check⟩ := H
  rcases List.forall_iff_forall_mem.mp check p hp with h₀ | h₁
  · exact Or.inl h₀
  · right
    have HB := affinePowerSum_nonpos_of_certificate p.omittedWeights (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (omittedCornerPowerRows r main data)
      hlo hl hh valid h₁ (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at HB
    simp_rw [← omittedCornerArgs_affine] at HB
    rw [Fin.sum_univ_four] at HB
    rw [Fin.sum_univ_three]
    simp only [RayProfile.omittedWeights,omittedCornerArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Rat.cast_neg,Rat.cast_one,one_mul] at HB
    linarith only [HB]


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitZeroBox11Ray2R11

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩,
  ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)]⟩,
  ⟨![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)]⟩,
  ⟨![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)]⟩,
  ⟨![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)]⟩,
  ⟨![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)],![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)]⟩,
  ⟨![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)],![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_11 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def pw0 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (7488947/8388608:ℚ) (8354303635389,8354303635402) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (899661/8388608:ℚ) (290537981762,290537981772) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (30823243/33554432:ℚ) (8740976602314,8740976602325) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4828341/33554432:ℚ) (462953871680,462953871692) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (2731189/33554432:ℚ) (187648373570,187648373578) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (28726091/33554432:ℚ) (7817308571031,7817308571047) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw7]⟩

private def pw8 := cornerPower qLo qHi (15516749/16777216:ℚ) (8835668264018,8835668264029) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1260467/16777216:ℚ) (165273611402,165273611409) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2309043/16777216:ℚ) (431410802178,431410802190) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (14468173/16777216:ℚ) (7908189725718,7908189725734) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw8,pw9,pw10,pw11]⟩

private def pw12 := cornerPower qLo qHi (7962155/8388608:ℚ) (9206316533290,9206316533298) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (950741/8388608:ℚ) (317114128535,317114128545) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (6913579/8388608:ℚ) (7360101461103,7360101461121) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw12,pw13,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_1100000000 : Fin 3 → ℚ := ![(-14567/524288:ℚ), (181121/1048576:ℚ), (-3294643/4194304:ℚ)]

private def mixed_1100000000 : ℚ := (52333/65536:ℚ)

private def form_1100000000 : CornerBilinear := cornerBilinearOf 2 shift_1100000000 mixed_1100000000

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000) (cross:=mixed_1100000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000) (ps:=profiles) box_1100000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw17,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw19 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (15902985/16777216:ℚ) (9186783794454,9186783794462) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2971383/16777216:ℚ) (643408198999,643408199014) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (874231/16777216:ℚ) (92543220918,92543220924) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (13805833/16777216:ℚ) (7342118429011,7342118429029) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw23]⟩

private def pw24 := cornerPower qLo qHi (32949693/33554432:ℚ) (9715857655771,9715857655776) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4799043/33554432:ℚ) (458509353856,458509353869) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (2701891/33554432:ℚ) (184467962641,184467962649) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (26658237/33554432:ℚ) (6944371991065,6944371991085) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw24,pw25,pw26,pw27]⟩

private def pw28 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw28.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_1100000001 : Fin 3 → ℚ := ![(141545/1048576:ℚ), (65849/1048576:ℚ), (-3265825/4194304:ℚ)]

private def mixed_1100000001 : ℚ := (-59173/32768:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 2 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def pw33 := cornerPower qLo qHi (31455559/33554432:ℚ) (9026884062943,9026884062953) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (3147449/33554432:ℚ) (234957604356,234957604364) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (4196025/33554432:ℚ) (370611265657,370611265669) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (28309831/33554432:ℚ) (7638529732603,7638529732620) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (15995331/16777216:ℚ) (9271478899673,9271478899680) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (781885/16777216:ℚ) (77535459559,77535459565) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2879037/16777216:ℚ) (612004414682,612004414697) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (13898179/16777216:ℚ) (7420109320117,7420109320135) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw37,pw38,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (16353323/16777216:ℚ) (9602513248946,9602513248952) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (948181/16777216:ℚ) (105253945970,105253945976) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (2521045/16777216:ℚ) (495855436978,495855436991) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (13731883/16777216:ℚ) (7279883455343,7279883455362) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw19,pw15,![pw41,pw42,pw43,pw44]⟩

private def pw45 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw45.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw45 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000100 : Fin 3 → ℚ := ![(22853/262144:ℚ), (198075/262144:ℚ), (-6649559/8388608:ℚ)]

private def mixed_11000000100 : ℚ := (-293923/32768:ℚ)

private def form_11000000100 : CornerBilinear := cornerBilinearOf 2 shift_11000000100 mixed_11000000100

private theorem check_11000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100) (cross:=mixed_11000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100) (ps:=profiles) box_11000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw31,pw30,pw32] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private def pw46 := cornerPower qLo qHi (33161591/33554432:ℚ) (9815075779089,9815075779093) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2489993/33554432:ℚ) (162070066079,162070066087) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (4587145/33554432:ℚ) (426838555428,426838555440) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (26870135/33554432:ℚ) (7032062944271,7032062944290) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw50.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_11000000101 : Fin 3 → ℚ := ![(-140627/1048576:ℚ), (193111/524288:ℚ), (-13096079/16777216:ℚ)]

private def mixed_11000000101 : ℚ := (-15471/8192:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 2 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw31,pw17,pw51] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def box_11000000110 : RayRectangle := box_1100000011.half false false

private def box_110000001100 : RayRectangle := box_11000000110.half true false

private def pw52 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (32531553/33554432:ℚ) (9521163609571,9521163609577) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (4168607/33554432:ℚ) (366780339668,366780339679) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (3120031/33554432:ℚ) (231721844416,231721844425) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (27288673/33554432:ℚ) (7206458986407,7206458986426) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw52,![pw53,pw54,pw55,pw56]⟩

private def pw57 := cornerPower qLo qHi (8159535/8388608:ℚ) (9570654384614,9570654384620) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (753361/8388608:ℚ) (219301057180,219301057189) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1015505/8388608:ℚ) (352027806804,352027806814) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (6848815/8388608:ℚ) (7251123059097,7251123059115) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw52,pw3,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (33029603/33554432:ℚ) (9753230636630,9753230636634) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (3670557/33554432:ℚ) (299793792313,299793792323) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (26738147/33554432:ℚ) (6977393895066,6977393895086) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw52,pw52,![pw61,pw62,pw62,pw63]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw28.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001100 : Fin 3 → ℚ := ![(-212043/131072:ℚ), (-741585/524288:ℚ), (-5480309/8388608:ℚ)]

private def mixed_110000001100 : ℚ := (145735/8192:ℚ)

private def form_110000001100 : CornerBilinear := cornerBilinearOf 2 shift_110000001100 mixed_110000001100

private theorem check_110000001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001100) (cross:=mixed_110000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001100) (ps:=profiles) box_110000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw31,pw31,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_110000001101 : RayRectangle := box_11000000110.half true true

private def pw64 := cornerPower qLo qHi (16737827/16777216:ℚ) (9962814328287,9962814328290) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2136541/16777216:ℚ) (381456332306,381456332317) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1612253/16777216:ℚ) (244139878728,244139878737) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (13067811/16777216:ℚ) (6729836961008,6729836961029) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw52,pw19,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw68.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001101 : Fin 3 → ℚ := ![(109971/524288:ℚ), (80985/262144:ℚ), (-13671283/16777216:ℚ)]

private def mixed_110000001101 : ℚ := (-27911/16384:ℚ)

private def form_110000001101 : CornerBilinear := cornerBilinearOf 2 shift_110000001101 mixed_110000001101

private theorem check_110000001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001101) (cross:=mixed_110000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001101) (ps:=profiles) box_110000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt5 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw17,pw31,pw51] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_11000000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000110 :=
  adaptiveCornerCheck_split box_11000000110 true check_110000001100 check_110000001101

private def box_11000000111 : RayRectangle := box_1100000011.half false true

private def box_110000001110 : RayRectangle := box_11000000111.half true false

private def box_1100000011100 : RayRectangle := box_110000001110.half false false

private def pw69 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (32903555/33554432:ℚ) (9694303570753,9694303570758) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2748029/33554432:ℚ) (189485486940,189485486948) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4320893/33554432:ℚ) (388243165276,388243165288) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (27136387/33554432:ℚ) (7142822164020,7142822164039) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw69,pw3,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (8327335/8388608:ℚ) (9884476992750,9884476992754) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (847705/8388608:ℚ) (264397142392,264397142401) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (978777/8388608:ℚ) (332062816729,332062816740) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (6623399/8388608:ℚ) (6876518427073,6876518427093) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw69,pw52,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (7/64:ℚ) pw68.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000011100 : Fin 3 → ℚ := ![(25373/262144:ℚ), (218757/524288:ℚ), (-3414343/4194304:ℚ)]

private def mixed_1100000011100 : ℚ := (-7161/4096:ℚ)

private def form_1100000011100 : CornerBilinear := cornerBilinearOf 2 shift_1100000011100 mixed_1100000011100

private theorem check_1100000011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011100) (cross:=mixed_1100000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011100) (ps:=profiles) box_1100000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw31,pw17,pw51] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1100000011101 : RayRectangle := box_110000001110.half false true

private def box_11000000111010 : RayRectangle := box_1100000011101.half true false

private def pw79 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (33110197/33554432:ℚ) (9790977126417,9790977126421) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (3065675/33554432:ℚ) (225356080166,225356080175) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (4114251/33554432:ℚ) (359229085348,359229085359) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (26818741/33554432:ℚ) (7010756978452,7010756978472) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw69,pw79,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (8343969/8388608:ℚ) (9915789434399,9915789434403) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (699999/8388608:ℚ) (195196202614,195196202622) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (1093215/8388608:ℚ) (395669926075,395669926086) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (6640033/8388608:ℚ) (6903910327187,6903910327207) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw19,pw79,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (7/64:ℚ) (1/8:ℚ) pw88.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((7/64:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(7/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw28.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_11000000111010 : Fin 3 → ℚ := ![(4335/32768:ℚ), (109003/262144:ℚ), (-13707523/16777216:ℚ)]

private def mixed_11000000111010 : ℚ := (-7643/4096:ℚ)

private def form_11000000111010 : CornerBilinear := cornerBilinearOf 2 shift_11000000111010 mixed_11000000111010

private theorem check_11000000111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000111010) (cross:=mixed_11000000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000111010) (ps:=profiles) box_11000000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt9 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw68,pw17,pw89] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_11000000111011 : RayRectangle := box_1100000011101.half true true

private def box_110000001110110 : RayRectangle := box_11000000111011.half false false

private def pw90 := cornerPower qLo qHi (15/128:ℚ) (334358031722,334358031733) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (8310983/8388608:ℚ) (9853731039677,9853731039681) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (732985/8388608:ℚ) (209974675055,209974675063) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1060665/8388608:ℚ) (377160926661,377160926672) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (6672583/8388608:ℚ) (6957627939308,6957627939328) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw90,pw79,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (130651/131072:ℚ) (9949139246147,9949139246151) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (12709/131072:ℚ) (247628886830,247628886839) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (15781/131072:ℚ) (348999220282,348999220293) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (103003/131072:ℚ) (6825237081027,6825237081047) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw90,pw52,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (7/64:ℚ) (15/128:ℚ) pw88.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((7/64:ℚ):ℝ) ((15/128:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw88 (B:=(7/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (5/64:ℚ) (3/32:ℚ) pw100.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw100 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000001110110 : Fin 3 → ℚ := ![(7621/65536:ℚ), (113135/262144:ℚ), (-6857823/8388608:ℚ)]

private def mixed_110000001110110 : ℚ := (-3581/2048:ℚ)

private def form_110000001110110 : CornerBilinear := cornerBilinearOf 2 shift_110000001110110 mixed_110000001110110

private theorem check_110000001110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001110110) (cross:=mixed_110000001110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001110110) (ps:=profiles) box_110000001110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw31,pw17,pw89] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_110000001110111 : RayRectangle := box_11000000111011.half false true

private theorem check_110000001110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001110111 :=
  adaptiveCornerCheck_omitted (r:=box_110000001110111) (main:=2) ![⟨(352194299206,352194299217),
    (2853188537374,2853188537442),
    (2962962962958,2962962963027)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6923483362329,6923483362349),
    (8655380965571,8655380965596),
    (8806340693318,8806340693342)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000000111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000111011 :=
  adaptiveCornerCheck_split box_11000000111011 false check_110000001110110 check_110000001110111

private theorem check_1100000011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011101 :=
  adaptiveCornerCheck_split box_1100000011101 true check_11000000111010 check_11000000111011

private theorem check_110000001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001110 :=
  adaptiveCornerCheck_split box_110000001110 false check_1100000011100 check_1100000011101

private def box_110000001111 : RayRectangle := box_11000000111.half true true

private def box_1100000011110 : RayRectangle := box_110000001111.half false false

private def box_11000000111100 : RayRectangle := box_1100000011110.half true false

private def pw101 := cornerPower qLo qHi (4157005/4194304:ℚ) (9859419909310,9859419909314) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (496051/4194304:ℚ) (339256400757,339256400768) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (430515/4194304:ℚ) (271014521417,271014521426) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3305037/4194304:ℚ) (6854604601019,6854604601039) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw52,pw69,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower qLo qHi (33501455/33554432:ℚ) (9974987573677,9974987573680) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (3722993/33554432:ℚ) (306610057395,306610057405) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (26161423/33554432:ℚ) (6740369973383,6740369973404) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw69,pw69,![pw105,pw106,pw106,pw107]⟩

private def shift_11000000111100 : Fin 3 → ℚ := ![(-223525/262144:ℚ), (-170225/262144:ℚ), (-11979751/16777216:ℚ)]

private def mixed_11000000111100 : ℚ := (17161/2048:ℚ)

private def form_11000000111100 : CornerBilinear := cornerBilinearOf 2 shift_11000000111100 mixed_11000000111100

private theorem check_11000000111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000111100) (cross:=mixed_11000000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000111100) (ps:=profiles) box_11000000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt20 pt15 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw31,pw31,pw89] (by decide +kernel) (gx:=gap6Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11000000111101 : RayRectangle := box_1100000011110.half true true

private theorem check_11000000111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000111101 :=
  adaptiveCornerCheck_omitted (r:=box_11000000111101) (main:=2) ![⟨(266507636803,266507636813),
    (2504042796019,2504042796085),
    (2740331535159,2740331535227)⟩,⟨(334358031722,334358031733),
    (2740331535159,2740331535227),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8553695213410,8553695213437),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011110 :=
  adaptiveCornerCheck_split box_1100000011110 true check_11000000111100 check_11000000111101

private def box_1100000011111 : RayRectangle := box_110000001111.half false true

private theorem check_1100000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000011111) (main:=2) ![⟨(334358031722,334358031733),
    (2740331535159,2740331535227),
    (2962962962958,2962962963027)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6655154858678,6655154858699),
    (8451144436577,8451144436606),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001111 :=
  adaptiveCornerCheck_split box_110000001111 false check_1100000011110 check_1100000011111

private theorem check_11000000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000111 :=
  adaptiveCornerCheck_split box_11000000111 true check_110000001110 check_110000001111

private theorem check_1100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_split box_1100000011 false check_11000000110 check_11000000111

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half false false

private def box_11000001000 : RayRectangle := box_1100000100.half true false

private def pw108 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16221011/16777216:ℚ) (9479665548933,9479665548940) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (3701933/16777216:ℚ) (911596888222,911596888240) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (556205/16777216:ℚ) (45193059463,45193059467) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (13075283/16777216:ℚ) (6735936965732,6735936965753) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw108,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (32393855/33554432:ℚ) (9457367594780,9457367594787) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (5354881/33554432:ℚ) (545487470907,545487470921) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (2209153/33554432:ℚ) (134069075046,134069075053) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (27150975/33554432:ℚ) (7148909129435,7148909129454) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw19,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (33092277/33554432:ℚ) (9782579578131,9782579578135) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6753611/33554432:ℚ) (788001703184,788001703200) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1510731/33554432:ℚ) (73408869399,73408869404) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (25752245/33554432:ℚ) (6574044781178,6574044781200) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw108,![pw117,pw118,pw119,pw120]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw31.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def shift_11000001000 : Fin 3 → ℚ := ![(61143/524288:ℚ), (103131/262144:ℚ), (-6878325/8388608:ℚ)]

private def mixed_11000001000 : ℚ := (-31185/16384:ℚ)

private def form_11000001000 : CornerBilinear := cornerBilinearOf 2 shift_11000001000 mixed_11000001000

private theorem check_11000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001000) (cross:=mixed_11000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001000) (ps:=profiles) box_11000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw121,pw68,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11000001001 : RayRectangle := box_1100000100.half true true

private theorem check_11000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001001 :=
  adaptiveCornerCheck_omitted (r:=box_11000001001) (main:=2) ![⟨(13717421123,13717421127),
    (0,0),
    (1316872427980,1316872428031)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8243344026051,8243344026083),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000100 :=
  adaptiveCornerCheck_split box_1100000100 true check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half false true

private def box_11000001010 : RayRectangle := box_1100000101.half true false

private def box_110000010100 : RayRectangle := box_11000001010.half true false

private def pw122 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (16378231/16777216:ℚ) (9625704818183,9625704818188) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3020425/16777216:ℚ) (660320465991,660320466006) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (923273/16777216:ℚ) (100905410992,100905410998) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (13232503/16777216:ℚ) (6864760690325,6864760690345) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw122,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (33341197/33554432:ℚ) (9899464623537,9899464623541) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (5456115/33554432:ℚ) (561922440098,561922440112) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (2310387/33554432:ℚ) (143936288198,143936288205) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (26001165/33554432:ℚ) (6675044643282,6675044643303) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw122,![pw127,pw128,pw129,pw130]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw31.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000010100 : Fin 3 → ℚ := ![(42019/262144:ℚ), (95289/262144:ℚ), (-13725961/16777216:ℚ)]

private def mixed_110000010100 : ℚ := (-28897/16384:ℚ)

private def form_110000010100 : CornerBilinear := cornerBilinearOf 2 shift_110000010100 mixed_110000010100

private theorem check_110000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010100) (cross:=mixed_110000010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010100) (ps:=profiles) box_110000010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt5 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw68,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_110000010101 : RayRectangle := box_11000001010.half true true

private theorem check_110000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000010101 :=
  adaptiveCornerCheck_omitted (r:=box_110000010101) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001010 :=
  adaptiveCornerCheck_split box_11000001010 true check_110000010100 check_110000010101

private def box_11000001011 : RayRectangle := box_1100000101.half true true

private theorem check_11000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001011 :=
  adaptiveCornerCheck_omitted (r:=box_11000001011) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8031758343689,8031758343724),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000101 :=
  adaptiveCornerCheck_split box_1100000101 true check_11000001010 check_11000001011

private theorem check_110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_split box_110000010 false check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private theorem check_1100000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000110 :=
  adaptiveCornerCheck_omitted (r:=box_1100000110) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (8031758343689,8031758343724),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1100000111 : RayRectangle := box_110000011.half true true

private theorem check_1100000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000111 :=
  adaptiveCornerCheck_omitted (r:=box_1100000111) (main:=2) ![⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_split box_110000011 true check_1100000110 check_1100000111

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def box_1100001000 : RayRectangle := box_110000100.half false false

private def box_11000010000 : RayRectangle := box_1100001000.half true false

private def box_110000100000 : RayRectangle := box_11000010000.half true false

private def pw131 := cornerPower qLo qHi (32239727/33554432:ℚ) (9386147428599,9386147428606) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1838993/33554432:ℚ) (100252020775,100252020781) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (5509009/33554432:ℚ) (570581012567,570581012581) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (27521135/33554432:ℚ) (7304000594446,7304000594464) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw19,pw45,![pw131,pw132,pw133,pw134]⟩

private def pw135 := cornerPower qLo qHi (16493257/16777216:ℚ) (9733071831952,9733071831957) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (283959/16777216:ℚ) (15570249789,15570249793) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (3429687/16777216:ℚ) (807649970853,807649970870) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (13347529/16777216:ℚ) (6959580670324,6959580670344) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw108,pw0,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (16646117/16777216:ℚ) (9876432662636,9876432662640) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (393243/16777216:ℚ) (26086617898,26086617902) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (3276827/16777216:ℚ) (751344965486,751344965502) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (13238245/16777216:ℚ) (6869482632812,6869482632832) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw108,pw45,![pw139,pw140,pw141,pw142]⟩

private def gap13Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_110000100000 : Fin 3 → ℚ := ![(13181/262144:ℚ), (126389/262144:ℚ), (-6610871/8388608:ℚ)]

private def mixed_110000100000 : ℚ := (-56655/16384:ℚ)

private def form_110000100000 : CornerBilinear := cornerBilinearOf 2 shift_110000100000 mixed_110000100000

private theorem check_110000100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100000) (cross:=mixed_110000100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100000) (ps:=profiles) box_110000100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw143,pw51] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_110000100001 : RayRectangle := box_11000010000.half true true

private def box_1100001000010 : RayRectangle := box_110000100001.half false false

private def pw144 := cornerPower qLo qHi (32899509/33554432:ℚ) (9692414261541,9692414261546) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (1179211/33554432:ℚ) (49569383054,49569383059) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (5897803/33554432:ℚ) (635709646066,635709646081) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (27132341/33554432:ℚ) (7141134275561,7141134275581) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw122,pw45,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (16581417/16777216:ℚ) (9815658892701,9815658892705) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (720087/16777216:ℚ) (68049575013,68049575018) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2817239/16777216:ℚ) (591314562397,591314562411) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (13435689/16777216:ℚ) (7032578539508,7032578539528) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw122,pw15,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw152.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001000010 : Fin 3 → ℚ := ![(-21193/32768:ℚ), (-1019151/262144:ℚ), (-1442761/2097152:ℚ)]

private def mixed_1100001000010 : ℚ := (101797/4096:ℚ)

private def form_1100001000010 : CornerBilinear := cornerBilinearOf 2 shift_1100001000010 mixed_1100001000010

private theorem check_1100001000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000010) (cross:=mixed_1100001000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000010) (ps:=profiles) box_1100001000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt8 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw51] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1100001000011 : RayRectangle := box_110000100001.half false true

private def box_11000010000110 : RayRectangle := box_1100001000011.half false false

private def pw153 := cornerPower qLo qHi (11/64:ℚ) (613537095697,613537095711) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33101625/33554432:ℚ) (9786959842396,9786959842400) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (977095/33554432:ℚ) (36795425316,36795425321) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (6219975/33554432:ℚ) (691622101025,691622101040) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (26810169/33554432:ℚ) (7007205680778,7007205680797) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw153,pw45,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (8344205/8388608:ℚ) (9916233952245,9916233952249) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (306547/8388608:ℚ) (52735523087,52735523092) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1486195/8388608:ℚ) (643753835391,643753835406) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (6640269/8388608:ℚ) (6904299247309,6904299247329) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw153,pw15,![pw158,pw159,pw160,pw161]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (11/64:ℚ) pw17.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((11/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010000110 : Fin 3 → ℚ := ![(35949/131072:ℚ), (117519/262144:ℚ), (-3489127/4194304:ℚ)]

private def mixed_11000010000110 : ℚ := (-5935/2048:ℚ)

private def form_11000010000110 : CornerBilinear := cornerBilinearOf 2 shift_11000010000110 mixed_11000010000110

private theorem check_11000010000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010000110) (cross:=mixed_11000010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010000110) (ps:=profiles) box_11000010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_11000010000111 : RayRectangle := box_1100001000011.half false true

private def box_110000100001110 : RayRectangle := box_11000010000111.half true false

private def pw162 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (4155125/4194304:ℚ) (9852353639696,9852353639700) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (137483/4194304:ℚ) (44387877716,44387877720) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (760075/4194304:ℚ) (667220434463,667220434478) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (3335925/4194304:ℚ) (6956416570941,6956416570961) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw153,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (33438371/33554432:ℚ) (9945233420587,9945233420590) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (902493/33554432:ℚ) (32443208442,32443208446) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (6407517/33554432:ℚ) (724964376982,724964376998) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (26360483/33554432:ℚ) (6821838485411,6821838485432) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw108,pw162,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (11/64:ℚ) (3/16:ℚ) pw171.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((11/64:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(11/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (3/128:ℚ) pw152.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000100001110 : Fin 3 → ℚ := ![(85059/262144:ℚ), (66079/131072:ℚ), (-3524431/4194304:ℚ)]

private def mixed_110000100001110 : ℚ := (-3381/1024:ℚ)

private def form_110000100001110 : CornerBilinear := cornerBilinearOf 2 shift_110000100001110 mixed_110000100001110

private theorem check_110000100001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100001110) (cross:=mixed_110000100001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100001110) (ps:=profiles) box_110000100001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt29 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw143,pw89] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_110000100001111 : RayRectangle := box_11000010000111.half true true

private def box_1100001000011110 : RayRectangle := box_110000100001111.half false false

private def pw172 := cornerPower qLo qHi (23/128:ℚ) (658322613190,658322613205) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (33341101/33554432:ℚ) (9899419446226,9899419446229) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (999763/33554432:ℚ) (38157549852,38157549857) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (6242643/33554432:ℚ) (695621317021,695621317036) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (26525357/33554432:ℚ) (6889588953709,6889588953729) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw172,pw162,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (33480003/33554432:ℚ) (9964865858263,9964865858266) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1123005/33554432:ℚ) (45877181150,45877181155) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6103741/33554432:ℚ) (671249523894,671249523909) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (26402115/33554432:ℚ) (6838922693684,6838922693705) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw172,pw15,![pw177,pw178,pw179,pw180]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (11/64:ℚ) (23/128:ℚ) pw171.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((11/64:ℚ):ℝ) ((23/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw171 (B:=(11/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (1/32:ℚ) pw181.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001000011110 : Fin 3 → ℚ := ![(40217/131072:ℚ), (3941/8192:ℚ), (-7028757/8388608:ℚ)]

private def mixed_1100001000011110 : ℚ := (-1541/512:ℚ)

private def form_1100001000011110 : CornerBilinear := cornerBilinearOf 2 shift_1100001000011110 mixed_1100001000011110

private theorem check_1100001000011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000011110) (cross:=mixed_1100001000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000011110) (ps:=profiles) box_1100001000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_1100001000011111 : RayRectangle := box_110000100001111.half false true

private def box_11000010000111110 : RayRectangle := box_1100001000011111.half true false

private def pw182 := cornerPower qLo qHi (7/256:ℚ) (33302640183,33302640187) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (33411005/33554432:ℚ) (9932336197770,9932336197773) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (1060931/33554432:ℚ) (41923428225,41923428229) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (6172739/33554432:ℚ) (683315839624,683315839640) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (26464189/33554432:ℚ) (6864424805385,6864424805405) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw172,pw182,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (33509921/33554432:ℚ) (9978983137266,9978983137269) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (962015/33554432:ℚ) (35899424731,35899424735) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6335967/33554432:ℚ) (712175494709,712175494724) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (26300961/33554432:ℚ) (6797440297392,6797440297413) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw108,pw182,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower (2-qHi) (2-qLo) (128/23:ℚ) (20389334016114,20389334016490) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (23/128:ℚ) (3/16:ℚ) pw191.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((23/128:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(23/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw192 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/128:ℚ) (7/256:ℚ) pw181.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/128:ℚ):ℝ) ((7/256:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw181 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010000111110 : Fin 3 → ℚ := ![(21839/65536:ℚ), (16745/32768:ℚ), (-14134399/16777216:ℚ)]

private def mixed_11000010000111110 : ℚ := (-823/256:ℚ)

private def form_11000010000111110 : CornerBilinear := cornerBilinearOf 2 shift_11000010000111110 mixed_11000010000111110

private theorem check_11000010000111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010000111110) (cross:=mixed_11000010000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010000111110) (ps:=profiles) box_11000010000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw143,pw89] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_11000010000111111 : RayRectangle := box_1100001000011111.half true true

private def box_110000100001111110 : RayRectangle := box_11000010000111111.half false false

private def pw193 := cornerPower qLo qHi (47/256:ℚ) (681149378361,681149378376) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16730407/16777216:ℚ) (9955815109948,9955815109951) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (505561/16777216:ℚ) (38846965383,38846965388) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (3127001/16777216:ℚ) (697628534744,697628534759) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (13191463/16777216:ℚ) (6831046289914,6831046289934) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw193,pw182,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (16765299/16777216:ℚ) (9988744214940,9988744214943) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (536205/16777216:ℚ) (42644640052,42644640057) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (3092109/16777216:ℚ) (685330967969,685330967985) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (13160819/16777216:ℚ) (6805912184170,6805912184190) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw193,pw15,![pw198,pw199,pw200,pw201]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (23/128:ℚ) (47/256:ℚ) pw191.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((23/128:ℚ):ℝ) ((47/256:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw191 (B:=(23/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw202 := cornerPower (2-qHi) (2-qLo) (256/7:ℚ) (44541261777816,44541261779528) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/256:ℚ) (1/32:ℚ) pw202.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/256:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw202 (B:=(7/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000100001111110 : Fin 3 → ℚ := ![(21229/65536:ℚ), (16347/32768:ℚ), (-14112681/16777216:ℚ)]

private def mixed_110000100001111110 : ℚ := (-393/128:ℚ)

private def form_110000100001111110 : CornerBilinear := cornerBilinearOf 2 shift_110000100001111110 mixed_110000100001111110

private theorem check_110000100001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100001111110) (cross:=mixed_110000100001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100001111110) (ps:=profiles) box_110000100001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt37 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110000100001111111 : RayRectangle := box_11000010000111111.half false true

private theorem check_110000100001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100001111111 :=
  adaptiveCornerCheck_omitted (r:=box_110000100001111111) (main:=2) ![⟨(692670127970,692670127985),
    (3710090231080,3710090231150),
    (3756064194031,3756064194101)⟩,⟨(37150892412,37150892417),
    (1217925126736,1217925126785),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6815682404196,6815682404217),
    (8655380965571,8655380965596),
    (8705907122863,8705907122888)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000010000111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010000111111 :=
  adaptiveCornerCheck_split box_11000010000111111 false check_110000100001111110 check_110000100001111111

private theorem check_1100001000011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000011111 :=
  adaptiveCornerCheck_split box_1100001000011111 true check_11000010000111110 check_11000010000111111

private theorem check_110000100001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100001111 :=
  adaptiveCornerCheck_split box_110000100001111 false check_1100001000011110 check_1100001000011111

private theorem check_11000010000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010000111 :=
  adaptiveCornerCheck_split box_11000010000111 true check_110000100001110 check_110000100001111

private theorem check_1100001000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000011 :=
  adaptiveCornerCheck_split box_1100001000011 false check_11000010000110 check_11000010000111

private theorem check_110000100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100001 :=
  adaptiveCornerCheck_split box_110000100001 false check_1100001000010 check_1100001000011

private theorem check_11000010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010000 :=
  adaptiveCornerCheck_split box_11000010000 true check_110000100000 check_110000100001

private def box_11000010001 : RayRectangle := box_1100001000.half true true

private def box_110000100010 : RayRectangle := box_11000010001.half false false

private def box_1100001000100 : RayRectangle := box_110000100010.half true false

private def pw203 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (32938765/33554432:ℚ) (9710750873797,9710750873802) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (2188531/33554432:ℚ) (132090904661,132090904668) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4809971/33554432:ℚ) (460165285083,460165285096) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (27171597/33554432:ℚ) (7157517096129,7157517096148) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw19,pw203,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (33414083/33554432:ℚ) (9933786508903,9933786508907) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1713213/33554432:ℚ) (89603686124,89603686129) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (5383229/33554432:ℚ) (550071504618,550071504632) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (26598339/33554432:ℚ) (6919657750122,6919657750142) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw122,pw203,![pw208,pw209,pw210,pw211]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw50.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001000100 : Fin 3 → ℚ := ![(13295/65536:ℚ), (106545/262144:ℚ), (-1724185/2097152:ℚ)]

private def mixed_1100001000100 : ℚ := (-9565/4096:ℚ)

private def form_1100001000100 : CornerBilinear := cornerBilinearOf 2 shift_1100001000100 mixed_1100001000100

private theorem check_1100001000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000100) (cross:=mixed_1100001000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000100) (ps:=profiles) box_1100001000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt42 pt31 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw68,pw30,pw51] (by decide +kernel) (gx:=gap12Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1100001000101 : RayRectangle := box_110000100010.half true true

private def box_11000010001010 : RayRectangle := box_1100001000101.half false false

private def pw212 := cornerPower qLo qHi (9/64:ℚ) (446386514298,446386514310) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33180625/33554432:ℚ) (9824006371140,9824006371145) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1946671/33554432:ℚ) (109713859860,109713859867) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5092399/33554432:ℚ) (503719970887,503719970901) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (26889169/33554432:ℚ) (7039959758450,7039959758470) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw212,pw203,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (33412013/33554432:ℚ) (9932811144856,9932811144860) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (2239571/33554432:ℚ) (137006688444,137006688451) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (4861011/33554432:ℚ) (467928558410,467928558423) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (26596269/33554432:ℚ) (6918804238284,6918804238304) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw212,pw3,![pw217,pw218,pw219,pw220]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (9/64:ℚ) pw31.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((9/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw221 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw221.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010001010 : Fin 3 → ℚ := ![(22985/131072:ℚ), (53907/131072:ℚ), (-13763679/16777216:ℚ)]

private def mixed_11000010001010 : ℚ := (-4281/2048:ℚ)

private def form_11000010001010 : CornerBilinear := cornerBilinearOf 2 shift_11000010001010 mixed_11000010001010

private theorem check_11000010001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010001010) (cross:=mixed_11000010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010001010) (ps:=profiles) box_11000010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt9 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw68,pw17,pw89] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11000010001011 : RayRectangle := box_1100001000101.half false true

private def box_110000100010110 : RayRectangle := box_11000010001011.half true false

private def pw222 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (8324377/8388608:ℚ) (9878912575418,9878912575422) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (522983/8388608:ℚ) (122970093680,122970093687) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1243879/8388608:ℚ) (485518672402,485518672414) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (6685977/8388608:ℚ) (6979776796989,6979776797009) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw212,pw222,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (16767795/16777216:ℚ) (9991101336996,9991101336999) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (926925/16777216:ℚ) (101538749587,101538749594) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2630861/16777216:ℚ) (530523118649,530523118663) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (13228851/16777216:ℚ) (6861758086027,6861758086048) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw122,pw222,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (9/64:ℚ) (5/32:ℚ) pw231.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((9/64:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw231 (B:=(9/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw221.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw221 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000100010110 : Fin 3 → ℚ := ![(28215/131072:ℚ), (55805/131072:ℚ), (-13850685/16777216:ℚ)]

private def mixed_110000100010110 : ℚ := (-289/128:ℚ)

private def form_110000100010110 : CornerBilinear := cornerBilinearOf 2 shift_110000100010110 mixed_110000100010110

private theorem check_110000100010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100010110) (cross:=mixed_110000100010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100010110) (ps:=profiles) box_110000100010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt43 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_110000100010111 : RayRectangle := box_11000010001011.half true true

private def box_1100001000101110 : RayRectangle := box_110000100010111.half false false

private def pw232 := cornerPower qLo qHi (19/128:ℚ) (486326261651,486326261664) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (33417589/33554432:ℚ) (9935438582940,9935438582943) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1971851/33554432:ℚ) (111971634895,111971634902) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (5117579/33554432:ℚ) (507673351805,507673351818) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (26601845/33554432:ℚ) (6921103448665,6921103448686) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw232,pw222,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (16767141/16777216:ℚ) (9990483705843,9990483705846) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1058651/16777216:ℚ) (125342158684,125342158691) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2500443/16777216:ℚ) (489448323722,489448323735) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (13228197/16777216:ℚ) (6861220430967,6861220430987) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw232,pw3,![pw237,pw238,pw239,pw240]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (9/64:ℚ) (19/128:ℚ) pw231.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((9/64:ℚ):ℝ) ((19/128:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw231 (B:=(9/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw241 := cornerPower (2-qHi) (2-qLo) (128/7:ℚ) (33405946333373,33405946334411) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (7/128:ℚ) (1/16:ℚ) pw241.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((7/128:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw241 (B:=(7/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001000101110 : Fin 3 → ℚ := ![(26307/131072:ℚ), (55951/131072:ℚ), (-13832987/16777216:ℚ)]

private def mixed_1100001000101110 : ℚ := (-547/256:ℚ)

private def form_1100001000101110 : CornerBilinear := cornerBilinearOf 2 shift_1100001000101110 mixed_1100001000101110

private theorem check_1100001000101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000101110) (cross:=mixed_1100001000101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000101110) (ps:=profiles) box_1100001000101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt45 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw68,pw17,pw89] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1100001000101111 : RayRectangle := box_110000100010111.half false true

private theorem check_1100001000101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000101111 :=
  adaptiveCornerCheck_omitted (r:=box_1100001000101111) (main:=2) ![⟨(506766269719,506766269732),
    (3276303236396,3276303236466),
    (3376097236044,3376097236114)⟩,⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6869504839134,6869504839154),
    (8655380965571,8655380965596),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000100010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100010111 :=
  adaptiveCornerCheck_split box_110000100010111 false check_1100001000101110 check_1100001000101111

private theorem check_11000010001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001011 :=
  adaptiveCornerCheck_split box_11000010001011 true check_110000100010110 check_110000100010111

private theorem check_1100001000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000101 :=
  adaptiveCornerCheck_split box_1100001000101 false check_11000010001010 check_11000010001011

private theorem check_110000100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100010 :=
  adaptiveCornerCheck_split box_110000100010 true check_1100001000100 check_1100001000101

private def box_110000100011 : RayRectangle := box_11000010001.half false true

private def box_1100001000110 : RayRectangle := box_110000100011.half true false

private def box_11000010001100 : RayRectangle := box_1100001000110.half false false

private def box_110000100011000 : RayRectangle := box_11000010001100.half true false

private def pw242 := cornerPower qLo qHi (5/128:ℚ) (58612799235,58612799240) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (33289881/33554432:ℚ) (9875326321376,9875326321379) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1575271/33554432:ℚ) (78441222078,78441222083) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (5507431/33554432:ℚ) (570321992485,570321992499) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (26736281/33554432:ℚ) (6976622132517,6976622132537) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw122,pw242,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (16754659/16777216:ℚ) (9978698529398,9978698529401) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (677917/16777216:ℚ) (61842354160,61842354165) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2906141/16777216:ℚ) (621161395930,621161395945) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (13215715/16777216:ℚ) (6850961927771,6850961927792) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw153,pw242,![pw247,pw248,pw249,pw250]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (5/128:ℚ) pw50.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((5/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000100011000 : Fin 3 → ℚ := ![(34981/131072:ℚ), (58535/131072:ℚ), (-6977805/8388608:ℚ)]

private def mixed_110000100011000 : ℚ := (-5451/2048:ℚ)

private def form_110000100011000 : CornerBilinear := cornerBilinearOf 2 shift_110000100011000 mixed_110000100011000

private theorem check_110000100011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100011000) (cross:=mixed_110000100011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100011000) (ps:=profiles) box_110000100011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt50 pt33 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap15Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_110000100011001 : RayRectangle := box_11000010001100.half true true

private def box_1100001000110010 : RayRectangle := box_110000100011001.half false false

private def pw251 := cornerPower qLo qHi (21/128:ℚ) (569926980189,569926980203) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (2087549/2097152:ℚ) (9927520764267,9927520764270) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (91523/2097152:ℚ) (69870369343,69870369348) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (353667/2097152:ℚ) (595343924673,595343924688) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1661565/2097152:ℚ) (6914174922961,6914174922981) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw251,pw242,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (33527527/33554432:ℚ) (9987294252451,9987294252454) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1599769/33554432:ℚ) (80383473375,80383473381) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (5531929/33554432:ℚ) (574348096421,574348096435) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (26449639/33554432:ℚ) (6858444027150,6858444027170) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw251,pw203,![pw256,pw257,pw258,pw259]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (21/128:ℚ) pw17.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((21/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw260 := cornerPower (2-qHi) (2-qLo) (128/5:ℚ) (38412484107871,38412484109202) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (3/64:ℚ) pw260.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw260 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001000110010 : Fin 3 → ℚ := ![(16437/65536:ℚ), (28845/65536:ℚ), (-13927695/16777216:ℚ)]

private def mixed_1100001000110010 : ℚ := (-2541/1024:ℚ)

private def form_1100001000110010 : CornerBilinear := cornerBilinearOf 2 shift_1100001000110010 mixed_1100001000110010

private theorem check_1100001000110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001000110010) (cross:=mixed_1100001000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001000110010) (ps:=profiles) box_1100001000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt43 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_1100001000110011 : RayRectangle := box_110000100011001.half false true

private def box_11000010001100110 : RayRectangle := box_1100001000110011.half true false

private def box_110000100011001100 : RayRectangle := box_11000010001100110.half false false

private def pw261 := cornerPower qLo qHi (11/256:ℚ) (68170788409,68170788415) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (33464517/33554432:ℚ) (9957561443030,9957561443033) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1531707/33554432:ℚ) (75030902839,75030902844) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (5594939/33554432:ℚ) (584751350710,584751350724) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (26517701/33554432:ℚ) (6886437460868,6886437460889) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw251,pw261,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (43/256:ℚ) (591583715176,591583715190) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4181919/4194304:ℚ) (9953239439634,9953239439637) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (176225/4194304:ℚ) (65788909909,65788909914) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (716897/4194304:ℚ) (608151510989,608151511004) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (3313567/4194304:ℚ) (6882665507688,6882665507708) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw266,pw242,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (16759873/16777216:ℚ) (9983620826834,9983620826837) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (738239/16777216:ℚ) (70788393125,70788393130) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (2835391/16777216:ℚ) (597364561265,597364561279) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (13220929/16777216:ℚ) (6855246436350,6855246436371) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw266,pw261,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower (2-qHi) (2-qLo) (128/21:ℚ) (21173885812807,21173885813218) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (21/128:ℚ) (43/256:ℚ) pw275.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((21/128:ℚ):ℝ) ((43/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw275 (B:=(21/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (5/128:ℚ) (11/256:ℚ) pw260.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((5/128:ℚ):ℝ) ((11/256:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw260 (B:=(5/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000100011001100 : Fin 3 → ℚ := ![(8789/32768:ℚ), (29565/65536:ℚ), (-6986001/8388608:ℚ)]

private def mixed_110000100011001100 : ℚ := (-661/256:ℚ)

private def form_110000100011001100 : CornerBilinear := cornerBilinearOf 2 shift_110000100011001100 mixed_110000100011001100

private theorem check_110000100011001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100011001100) (cross:=mixed_110000100011001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100011001100) (ps:=profiles) box_110000100011001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_110000100011001101 : RayRectangle := box_11000010001100110.half false true

private theorem check_110000100011001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011001101 :=
  adaptiveCornerCheck_omitted (r:=box_110000100011001101) (main:=2) ![⟨(602523502976,602523502991),
    (3521986769428,3521986769498),
    (3569670374969,3569670375039)⟩,⟨(63325220020,63325220025),
    (1500487660462,1500487660517),
    (1586520166651,1586520166707)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6869504839134,6869504839154),
    (8680670126738,8680670126763),
    (8731092318997,8731092319022)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000010001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001100110 :=
  adaptiveCornerCheck_split box_11000010001100110 false check_110000100011001100 check_110000100011001101

private def box_11000010001100111 : RayRectangle := box_1100001000110011.half true true

private theorem check_11000010001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001100111 :=
  adaptiveCornerCheck_omitted (r:=box_11000010001100111) (main:=2) ![⟨(591583715176,591583715190),
    (3473840641162,3473840641232),
    (3569670374969,3569670375039)⟩,⟨(73146957020,73146957025),
    (1586520166651,1586520166707),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6842574090571,6842574090592),
    (8655380965571,8655380965596),
    (8731092318997,8731092319022)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001000110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000110011 :=
  adaptiveCornerCheck_split box_1100001000110011 true check_11000010001100110 check_11000010001100111

private theorem check_110000100011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011001 :=
  adaptiveCornerCheck_split box_110000100011001 false check_1100001000110010 check_1100001000110011

private theorem check_11000010001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001100 :=
  adaptiveCornerCheck_split box_11000010001100 true check_110000100011000 check_110000100011001

private def box_11000010001101 : RayRectangle := box_1100001000110.half false true

private def box_110000100011010 : RayRectangle := box_11000010001101.half true false

private def box_1100001000110100 : RayRectangle := box_110000100011010.half false false

private def box_11000010001101000 : RayRectangle := box_1100001000110100.half true false

private def pw276 := cornerPower qLo qHi (9/256:ℚ) (49598501587,49598501592) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (33443471/33554432:ℚ) (9947637663856,9947637663860) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1290609/33554432:ℚ) (57193814723,57193814728) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (5878129/33554432:ℚ) (632351836443,632351836458) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (26496655/33554432:ℚ) (6877776891187,6877776891207) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw153,pw276,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (33548125/33554432:ℚ) (9997021016799,9997021016802) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1185955/33554432:ℚ) (50019456945,50019456950) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (6035619/33554432:ℚ) (659414419679,659414419695) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (26339165/33554432:ℚ) (6813096486054,6813096486075) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw172,pw276,![pw281,pw282,pw283,pw284]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (9/256:ℚ) pw50.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((9/256:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010001101000 : Fin 3 → ℚ := ![(39657/131072:ℚ), (31247/65536:ℚ), (-7027633/8388608:ℚ)]

private def mixed_11000010001101000 : ℚ := (-1471/512:ℚ)

private def form_11000010001101000 : CornerBilinear := cornerBilinearOf 2 shift_11000010001101000 mixed_11000010001101000

private theorem check_11000010001101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010001101000) (cross:=mixed_11000010001101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010001101000) (ps:=profiles) box_11000010001101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt57 pt37 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw28,pw30,pw89] (by decide +kernel) (gx:=gap18Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_11000010001101001 : RayRectangle := box_1100001000110100.half true true

private theorem check_11000010001101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001101001 :=
  adaptiveCornerCheck_omitted (r:=box_11000010001101001) (main:=2) ![⟨(635784304415,635784304430),
    (3569670374969,3569670375039),
    (3663708456019,3663708456089)⟩,⟨(54036251293,54036251298),
    (1410801822968,1410801823021),
    (1500487660462,1500487660517)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6842574090571,6842574090592),
    (8655380965571,8655380965596),
    (8731092318997,8731092319022)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001000110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000110100 :=
  adaptiveCornerCheck_split box_1100001000110100 true check_11000010001101000 check_11000010001101001

private def box_1100001000110101 : RayRectangle := box_110000100011010.half false true

private theorem check_1100001000110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000110101 :=
  adaptiveCornerCheck_omitted (r:=box_1100001000110101) (main:=2) ![⟨(681149378361,681149378376),
    (3663708456019,3663708456089),
    (3756064194031,3756064194101)⟩,⟨(49598501587,49598501592),
    (1316872427980,1316872428031),
    (1500487660462,1500487660517)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8604644665766,8604644665792),
    (8705907122863,8705907122888)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000100011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011010 :=
  adaptiveCornerCheck_split box_110000100011010 false check_1100001000110100 check_1100001000110101

private def box_110000100011011 : RayRectangle := box_11000010001101.half true true

private theorem check_110000100011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011011 :=
  adaptiveCornerCheck_omitted (r:=box_110000100011011) (main:=2) ![⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(68170788409,68170788415),
    (1500487660462,1500487660517),
    (1669361864012,1669361864069)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6708507088709,6708507088730),
    (8553695213410,8553695213437),
    (8705907122863,8705907122888)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000010001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001101 :=
  adaptiveCornerCheck_split box_11000010001101 true check_110000100011010 check_110000100011011

private theorem check_1100001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000110 :=
  adaptiveCornerCheck_split box_1100001000110 false check_11000010001100 check_11000010001101

private def box_1100001000111 : RayRectangle := box_110000100011.half true true

private def box_11000010001110 : RayRectangle := box_1100001000111.half false false

private theorem check_11000010001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001110 :=
  adaptiveCornerCheck_omitted (r:=box_11000010001110) (main:=2) ![⟨(569926980189,569926980203),
    (3376097236044,3376097236114),
    (3569670374969,3569670375039)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8553695213410,8553695213437),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_11000010001111 : RayRectangle := box_1100001000111.half false true

private theorem check_11000010001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001111 :=
  adaptiveCornerCheck_omitted (r:=box_11000010001111) (main:=2) ![⟨(658322613190,658322613205),
    (3569670374969,3569670375039),
    (3756064194031,3756064194101)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8451144436577,8451144436606),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000111 :=
  adaptiveCornerCheck_split box_1100001000111 false check_11000010001110 check_11000010001111

private theorem check_110000100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100011 :=
  adaptiveCornerCheck_split box_110000100011 true check_1100001000110 check_1100001000111

private theorem check_11000010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010001 :=
  adaptiveCornerCheck_split box_11000010001 false check_110000100010 check_110000100011

private theorem check_1100001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001000 :=
  adaptiveCornerCheck_split box_1100001000 true check_11000010000 check_11000010001

private def box_1100001001 : RayRectangle := box_110000100.half false true

private def box_11000010010 : RayRectangle := box_1100001001.half true false

private def box_110000100100 : RayRectangle := box_11000010010.half true false

private def box_1100001001000 : RayRectangle := box_110000100100.half false false

private def box_11000010010000 : RayRectangle := box_1100001001000.half true false

private def pw285 := cornerPower qLo qHi (33141753/33554432:ℚ) (9805771147655,9805771147660) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (674823/33554432:ℚ) (20465200102,20465200106) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (6704135/33554432:ℚ) (778871673534,778871673550) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (26588153/33554432:ℚ) (6915458187018,6915458187038) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw108,pw78,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (8322503/8388608:ℚ) (9875387914183,9875387914187) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (66105/8388608:ℚ) (4635555303,4635555306) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1901113/8388608:ℚ) (951049791663,951049791681) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (6487495/8388608:ℚ) (6654229813043,6654229813064) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw289,pw0,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (8366305/8388608:ℚ) (9957892990271,9957892990275) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (87839/8388608:ℚ) (7273949114,7273949118) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1857311/8388608:ℚ) (916554307340,916554307357) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (6465761/8388608:ℚ) (6618931539601,6618931539622) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw289,pw78,![pw294,pw295,pw296,pw297]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw30.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := 4*(pw99.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010010000 : Fin 3 → ℚ := ![(110395/262144:ℚ), (95647/131072:ℚ), (-7194155/8388608:ℚ)]

private def mixed_11000010010000 : ℚ := (-19969/4096:ℚ)

private def form_11000010010000 : CornerBilinear := cornerBilinearOf 2 shift_11000010010000 mixed_11000010010000

private theorem check_11000010010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010000) (cross:=mixed_11000010010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010000) (ps:=profiles) box_11000010010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw50,pw121,pw89] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private def box_11000010010001 : RayRectangle := box_1100001001000.half true true

private def box_110000100100010 : RayRectangle := box_11000010010001.half false false

private def pw298 := cornerPower qLo qHi (13/64:ℚ) (799522910413,799522910430) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (4163919/4194304:ℚ) (9885423322096,9885423322100) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (63153/4194304:ℚ) (12935310338,12935310341) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (882353/4194304:ℚ) (845186574809,845186574826) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (3279183/4194304:ℚ) (6769812197029,6769812197050) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw298,pw78,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (8367529/8388608:ℚ) (9960202143509,9960202143512) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (152151/8388608:ℚ) (17374902867,17374902871) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1725015/8388608:ℚ) (815255945025,815255945042) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (6532521/8388608:ℚ) (6727576917871,6727576917892) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw298,pw45,![pw303,pw304,pw305,pw306]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (13/64:ℚ) pw30.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((13/64:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw307 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw307.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000100100010 : Fin 3 → ℚ := ![(25207/65536:ℚ), (79987/131072:ℚ), (-1784783/2097152:ℚ)]

private def mixed_110000100100010 : ℚ := (-8283/2048:ℚ)

private def form_110000100100010 : CornerBilinear := cornerBilinearOf 2 shift_110000100100010 mixed_110000100100010

private theorem check_110000100100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100100010) (cross:=mixed_110000100100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100100010) (ps:=profiles) box_110000100100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt29 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw50,pw143,pw89] (by decide +kernel) (gx:=gap39Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_110000100100011 : RayRectangle := box_11000010010001.half false true

private def box_1100001001000110 : RayRectangle := box_110000100100011.half true false

private def box_11000010010001100 : RayRectangle := box_1100001001000110.half false false

private def pw308 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (16695697/16777216:ℚ) (9923097600554,9923097600558) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (278127/16777216:ℚ) (15066456650,15066456654) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3489391/16777216:ℚ) (830047053623,830047053640) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (13091217/16777216:ℚ) (6748952004388,6748952004409) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw298,pw308,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (27/128:ℚ) (848807304047,848807304064) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (16695203/16777216:ℚ) (9922632245012,9922632245015) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (213085/16777216:ℚ) (9877485090,9877485093) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (3620957/16777216:ℚ) (880195153653,880195153670) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (13025187/16777216:ℚ) (6695078527933,6695078527954) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw313,pw78,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (16736411/16777216:ℚ) (9961478488235,9961478488238) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (237413/16777216:ℚ) (11723652447,11723652451) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (3579749/16777216:ℚ) (864371533273,864371533291) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (13000859/16777216:ℚ) (6675269656583,6675269656604) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw313,pw308,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (13/64:ℚ) (27/128:ℚ) pw322.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((13/64:ℚ):ℝ) ((27/128:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(13/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw307.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010010001100 : Fin 3 → ℚ := ![(28383/65536:ℚ), (23609/32768:ℚ), (-902631/1048576:ℚ)]

private def mixed_11000010010001100 : ℚ := (-1187/256:ℚ)

private def form_11000010010001100 : CornerBilinear := cornerBilinearOf 2 shift_11000010010001100 mixed_11000010010001100

private theorem check_11000010010001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010001100) (cross:=mixed_11000010010001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010001100) (ps:=profiles) box_11000010010001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw50,pw143,pw89] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_11000010010001101 : RayRectangle := box_1100001001000110.half false true

private theorem check_11000010010001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010001101 :=
  adaptiveCornerCheck_omitted (r:=box_11000010010001101) (main:=2) ![⟨(873855376733,873855376750),
    (4023975367341,4023975367411),
    (4110497302741,4110497302810)⟩,⟨(6512533247,6512533250),
    (585276634656,585276634690),
    (741938606226,741938606264)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6681811320626,6681811320647),
    (8579196774658,8579196774684),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001001000110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001000110 :=
  adaptiveCornerCheck_split box_1100001001000110 false check_11000010010001100 check_11000010010001101

private def box_1100001001000111 : RayRectangle := box_110000100100011.half true true

private theorem check_1100001001000111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001000111 :=
  adaptiveCornerCheck_omitted (r:=box_1100001001000111) (main:=2) ![⟨(848807304047,848807304064),
    (3936112789734,3936112789804),
    (4110497302741,4110497302810)⟩,⟨(11100880060,11100880063),
    (741938606226,741938606264),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6681811320626,6681811320647),
    (8553695213410,8553695213437),
    (8680670126738,8680670126763)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000100100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100100011 :=
  adaptiveCornerCheck_split box_110000100100011 true check_1100001001000110 check_1100001001000111

private theorem check_11000010010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010001 :=
  adaptiveCornerCheck_split box_11000010010001 false check_110000100100010 check_110000100100011

private theorem check_1100001001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001000 :=
  adaptiveCornerCheck_split box_1100001001000 true check_11000010010000 check_11000010010001

private def box_1100001001001 : RayRectangle := box_110000100100.half false true

private theorem check_1100001001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001001001) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(4572473707,4572473710),
    (0,0),
    (877914951986,877914952028)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6443323155001,6443323155023),
    (8347703019937,8347703019968),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100100 :=
  adaptiveCornerCheck_split box_110000100100 false check_1100001001000 check_1100001001001

private def box_110000100101 : RayRectangle := box_11000010010.half true true

private def box_1100001001010 : RayRectangle := box_110000100101.half false false

private def box_11000010010100 : RayRectangle := box_1100001001010.half false false

private def box_110000100101000 : RayRectangle := box_11000010010100.half true false

private def box_1100001001010000 : RayRectangle := box_110000100101000.half false false

private def pw323 := cornerPower qLo qHi (25/128:ℚ) (751335153259,751335153276) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (4172857/4194304:ℚ) (9919076403336,9919076403339) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (86983/4194304:ℚ) (21485757348,21485757352) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (840647/4194304:ℚ) (782749664863,782749664880) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (3288121/4194304:ℚ) (6799081761798,6799081761819) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw323,pw45,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (16766337/16777216:ℚ) (9989724435479,9989724435482) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (404095/16777216:ℚ) (27236792258,27236792262) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (3287679/16777216:ℚ) (755292581619,755292581635) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (13096321/16777216:ℚ) (6753122959282,6753122959303) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw323,pw162,![pw328,pw329,pw330,pw331]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (25/128:ℚ) pw30.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((25/128:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001001010000 : Fin 3 → ℚ := ![(11953/32768:ℚ), (73279/131072:ℚ), (-1778063/2097152:ℚ)]

private def mixed_1100001001010000 : ℚ := (-3681/1024:ℚ)

private def form_1100001001010000 : CornerBilinear := cornerBilinearOf 2 shift_1100001001010000 mixed_1100001001010000

private theorem check_1100001001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001001010000) (cross:=mixed_1100001001010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001001010000) (ps:=profiles) box_1100001001010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt35 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw50,pw143,pw89] (by decide +kernel) (gx:=gap43Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100001001010001 : RayRectangle := box_110000100101000.half false true

private def box_11000010010100010 : RayRectangle := box_1100001001010001.half true false

private def pw332 := cornerPower qLo qHi (5/256:ℚ) (19537599744,19537599748) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (33458321/33554432:ℚ) (9954639475977,9954639475980) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (751471/33554432:ℚ) (24269965935,24269965939) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (6649711/33554432:ℚ) (768873997767,768873997783) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (26249361/33554432:ℚ) (6776315471836,6776315471857) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw323,pw332,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (16773791/16777216:ℚ) (9996764557106,9996764557109) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (331105/16777216:ℚ) (19862256606,19862256610) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3411297/16777216:ℚ) (800796867594,800796867611) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (13038239/16777216:ℚ) (6705714936547,6705714936568) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw298,pw332,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower (2-qHi) (2-qLo) (128/25:ℚ) (19695800241643,19695800241988) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (25/128:ℚ) (13/64:ℚ) pw341.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((25/128:ℚ):ℝ) ((13/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw341 (B:=(25/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (5/256:ℚ) pw152.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((5/256:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000010010100010 : Fin 3 → ℚ := ![(6477/16384:ℚ), (1253/2048:ℚ), (-3580595/4194304:ℚ)]

private def mixed_11000010010100010 : ℚ := (-2001/512:ℚ)

private def form_11000010010100010 : CornerBilinear := cornerBilinearOf 2 shift_11000010010100010 mixed_11000010010100010

private theorem check_11000010010100010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000010010100010) (cross:=mixed_11000010010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000010010100010) (ps:=profiles) box_11000010010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw50,pw143,pw89] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_11000010010100011 : RayRectangle := box_1100001001010001.half true true

private theorem check_11000010010100011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010100011 :=
  adaptiveCornerCheck_omitted (r:=box_11000010010100011) (main:=2) ![⟨(775290850464,775290850481),
    (3846835984695,3846835984765),
    (3936112789734,3936112789804)⟩,⟨(22723596135,22723596139),
    (1000325106974,1000325107019),
    (1112907909340,1112907909388)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6735242121909,6735242121930),
    (8604644665766,8604644665792),
    (8680670126738,8680670126763)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001010001 :=
  adaptiveCornerCheck_split box_1100001001010001 true check_11000010010100010 check_11000010010100011

private theorem check_110000100101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100101000 :=
  adaptiveCornerCheck_split box_110000100101000 false check_1100001001010000 check_1100001001010001

private def box_110000100101001 : RayRectangle := box_11000010010100.half true true

private theorem check_110000100101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100101001 :=
  adaptiveCornerCheck_omitted (r:=box_110000100101001) (main:=2) ![⟨(751335153259,751335153276),
    (3756064194031,3756064194101),
    (3936112789734,3936112789804)⟩,⟨(33302640183,33302640187),
    (1112907909340,1112907909388),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6708507088709,6708507088730),
    (8553695213410,8553695213437),
    (8705907122863,8705907122888)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000010010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010100 :=
  adaptiveCornerCheck_split box_11000010010100 true check_110000100101000 check_110000100101001

private def box_11000010010101 : RayRectangle := box_1100001001010.half false true

private theorem check_11000010010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010101 :=
  adaptiveCornerCheck_omitted (r:=box_11000010010101) (main:=2) ![⟨(848807304047,848807304064),
    (3936112789734,3936112789804),
    (4110497302741,4110497302810)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8451144436577,8451144436606),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001010 :=
  adaptiveCornerCheck_split box_1100001001010 false check_11000010010100 check_11000010010101

private def box_1100001001011 : RayRectangle := box_110000100101.half false true

private theorem check_1100001001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001011 :=
  adaptiveCornerCheck_omitted (r:=box_1100001001011) (main:=2) ![⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6234031151745,6234031151768),
    (8243344026051,8243344026083),
    (8553695213410,8553695213437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100101 :=
  adaptiveCornerCheck_split box_110000100101 false check_1100001001010 check_1100001001011

private theorem check_11000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010010 :=
  adaptiveCornerCheck_split box_11000010010 true check_110000100100 check_110000100101

private def box_11000010011 : RayRectangle := box_1100001001.half true true

private theorem check_11000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010011 :=
  adaptiveCornerCheck_omitted (r:=box_11000010011) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8031758343689,8031758343724),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001001 :=
  adaptiveCornerCheck_split box_1100001001 true check_11000010010 check_11000010011

private theorem check_110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_split box_110000100 false check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half true true

private def box_1100001010 : RayRectangle := box_110000101.half false false

private def box_11000010100 : RayRectangle := box_1100001010.half true false

private def box_110000101000 : RayRectangle := box_11000010100.half false false

private def box_1100001010000 : RayRectangle := box_110000101000.half false false

private def box_11000010100000 : RayRectangle := box_1100001010000.half true false

private def box_110000101000000 : RayRectangle := box_11000010100000.half false false

private def pw342 := cornerPower qLo qHi (17/128:ℚ) (407724319354,407724319366) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16643885/16777216:ℚ) (9874333803397,9874333803400) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1181907/16777216:ℚ) (149247377056,149247377064) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (2361555/16777216:ℚ) (447064133098,447064133110) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (13367085/16777216:ℚ) (6975749077927,6975749077947) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw342,pw3,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (8376501/8388608:ℚ) (9977134419565,9977134419568) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (667467/8388608:ℚ) (181014748226,181014748234) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1126219/8388608:ℚ) (414769131245,414769131257) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (6607029/8388608:ℚ) (6849600525525,6849600525546) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw342,pw79,![pw347,pw348,pw349,pw350]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (17/128:ℚ) pw31.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((17/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000101000000 : Fin 3 → ℚ := ![(20689/131072:ℚ), (111043/262144:ℚ), (-13761107/16777216:ℚ)]

private def mixed_110000101000000 : ℚ := (-3949/2048:ℚ)

private def form_110000101000000 : CornerBilinear := cornerBilinearOf 2 shift_110000101000000 mixed_110000101000000

private theorem check_110000101000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101000000) (cross:=mixed_110000101000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101000000) (ps:=profiles) box_110000101000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw68,pw17,pw89] (by decide +kernel) (gx:=gap46Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_110000101000001 : RayRectangle := box_11000010100000.half false true

private def box_1100001010000010 : RayRectangle := box_110000101000001.half true false

private def pw351 := cornerPower qLo qHi (9/128:ℚ) (148795504765,148795504772) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (4174743/4194304:ℚ) (9926182904252,9926182904255) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (314473/4194304:ℚ) (164738790199,164738790206) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (576617/4194304:ℚ) (430648523941,430648523953) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (3322775/4194304:ℚ) (6913004273670,6913004273691) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw342,pw351,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (33524243/33554432:ℚ) (9985743808673,9985743808676) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (2389485/33554432:ℚ) (151824471944,151824471951) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (4748781/33554432:ℚ) (450921517104,450921517116) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (26446355/33554432:ℚ) (6857094404936,6857094404956) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw212,pw351,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower (2-qHi) (2-qLo) (128/17:ℚ) (23114724042636,23114724043136) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (17/128:ℚ) (9/64:ℚ) pw360.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((17/128:ℚ):ℝ) ((9/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw360 (B:=(17/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (9/128:ℚ) pw28.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((9/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100001010000010 : Fin 3 → ℚ := ![(23277/131072:ℚ), (27925/65536:ℚ), (-13796647/16777216:ℚ)]

private def mixed_1100001010000010 : ℚ := (-257/128:ℚ)

private def form_1100001010000010 : CornerBilinear := cornerBilinearOf 2 shift_1100001010000010 mixed_1100001010000010

private theorem check_1100001010000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001010000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001010000010) (cross:=mixed_1100001010000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001010000010) (ps:=profiles) box_1100001010000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt73 pt45 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw68,pw17,pw89] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_1100001010000011 : RayRectangle := box_110000101000001.half true true

private theorem check_1100001010000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001010000011 :=
  adaptiveCornerCheck_omitted (r:=box_1100001010000011) (main:=2) ![⟨(426893862646,426893862658),
    (3069924286911,3069924286980),
    (3174304101681,3174304101751)⟩,⟨(162108753883,162108753890),
    (2116202734453,2116202734516),
    (2250731490695,2250731490759)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6869504839134,6869504839154),
    (8655380965571,8655380965596),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000101000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101000001 :=
  adaptiveCornerCheck_split box_110000101000001 true check_1100001010000010 check_1100001010000011

private theorem check_11000010100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010100000 :=
  adaptiveCornerCheck_split box_11000010100000 false check_110000101000000 check_110000101000001

private def box_11000010100001 : RayRectangle := box_1100001010000.half true true

private theorem check_11000010100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010100001 :=
  adaptiveCornerCheck_omitted (r:=box_11000010100001) (main:=2) ![⟨(407724319354,407724319366),
    (2962962962958,2962962963027),
    (3174304101681,3174304101751)⟩,⟨(204512365231,204512365239),
    (2250731490695,2250731490759),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8553695213410,8553695213437),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001010000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001010000 :=
  adaptiveCornerCheck_split box_1100001010000 true check_11000010100000 check_11000010100001

private def box_1100001010001 : RayRectangle := box_110000101000.half false true

private theorem check_1100001010001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001010001 :=
  adaptiveCornerCheck_omitted (r:=box_1100001010001) (main:=2) ![⟨(486326261651,486326261664),
    (3174304101681,3174304101751),
    (3376097236044,3376097236114)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6655154858678,6655154858699),
    (8451144436577,8451144436606),
    (8756226075852,8756226075877)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101000 :=
  adaptiveCornerCheck_split box_110000101000 false check_1100001010000 check_1100001010001

private def box_110000101001 : RayRectangle := box_11000010100.half false true

private theorem check_110000101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101001 :=
  adaptiveCornerCheck_omitted (r:=box_110000101001) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (8243344026051,8243344026083),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010100 :=
  adaptiveCornerCheck_split box_11000010100 false check_110000101000 check_110000101001

private def box_11000010101 : RayRectangle := box_1100001010.half true true

private theorem check_11000010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010101 :=
  adaptiveCornerCheck_omitted (r:=box_11000010101) (main:=2) ![⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8031758343689,8031758343724),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001010 :=
  adaptiveCornerCheck_split box_1100001010 true check_11000010100 check_11000010101

private def box_1100001011 : RayRectangle := box_110000101.half false true

private theorem check_1100001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001011 :=
  adaptiveCornerCheck_omitted (r:=box_1100001011) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_split box_110000101 false check_1100001010 check_1100001011

private theorem check_11000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private theorem check_11000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_omitted (r:=box_11000011) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted (r:=box_110001) (main:=2) ![⟨(370370370368,370370370380),
    (0,0),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private theorem check_1100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_omitted (r:=box_1100100) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private theorem check_1100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_omitted (r:=box_1100101) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private theorem check_110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_omitted (r:=box_110011) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted (r:=box_1101) (main:=2) ![⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(0,0),
    (6666666666663,6666666666715),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half true false

private theorem check_111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_omitted (r:=box_111000) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half true true

private theorem check_111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_omitted (r:=box_111001) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_omitted (r:=box_11101) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pw361 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (40809191/33554432:ℚ) (13637496149092,13637496149124) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (9522457/33554432:ℚ) (1358388921578,1358388921600) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (7254759/33554432:ℚ) (882670887176,882670887194) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw361,pw361,![pw362,pw363,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (45614461/33554432:ℚ) (16268928813159,16268928813216) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (21494403/33554432:ℚ) (4936616766027,4936616766054) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (4717187/33554432:ℚ) (446175866885,446175866897) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw361,pw365,![pw366,pw367,pw368,pw368]⟩

private def pw369 := cornerPower qLo qHi (47398357/33554432:ℚ) (17288830139256,17288830139322) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (2933291/33554432:ℚ) (210128046568,210128046577) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (19710507/33554432:ℚ) (4303195646929,4303195646956) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw365,pw361,![pw369,pw370,pw371,pw370]⟩

private def pw372 := cornerPower qLo qHi (54412255/33554432:ℚ) (21515817782721,21515817782835) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (12696609/33554432:ℚ) (2143124125967,2143124125992) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw365,pw365,![pw372,pw373,pw373,pw373]⟩

private def pw374 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw375 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw375.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw375 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw376 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private def pw377 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw378 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw379 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(2004035/4194304:ℚ), (2895983/4194304:ℚ), (-14846167/16777216:ℚ)]

private def mixed_1111 : ℚ := (-552157/1048576:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 2 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw376,pw377,pw378,pw379] (by decide +kernel) (gx:=gap49Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

def weights : Fin 8 → Fin 4 → ℚ := ![![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)], ![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)], ![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)], ![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11.horizontal.Contains x := hx
  have hY : box_11.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox11Ray2R11
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, (((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (229/600:ℚ), (241/600:ℚ), (0:ℚ)], ![(429/2000:ℚ), (7557/20000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ), (0:ℚ)], ![(5247/20000:ℚ), (5247/20000:ℚ), (4653/10000:ℚ), (1/100:ℚ)], ![(13/60:ℚ), (47/150:ℚ), (47/100:ℚ), (0:ℚ)], ![(429/2000:ℚ), (1551/5000:ℚ), (4653/10000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(8269752303/20971520000:ℚ), (12678640997/41943040000:ℚ), (12724894397/41943040000:ℚ)], ![(241/600:ℚ), (229/600:ℚ), (13/60:ℚ)], ![(8274687903/20971520000:ℚ), (8047898407/20971520000:ℚ), (464893369/2097152000:ℚ)], ![(47/100:ℚ), (53/200:ℚ), (53/200:ℚ)], ![(19372965737/41943040000:ℚ), (11267979819/41943040000:ℚ), (2825523611/10485760000:ℚ)], ![(47/100:ℚ), (47/150:ℚ), (13/60:ℚ)], ![(19373290487/41943040000:ℚ), (6630750779/20971520000:ℚ), (1861649591/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox11Ray2R11.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

