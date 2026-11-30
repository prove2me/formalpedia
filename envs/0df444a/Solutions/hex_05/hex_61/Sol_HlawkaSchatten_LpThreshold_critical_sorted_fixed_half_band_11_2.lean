-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_fixed_half_band_11_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:48:49.921317+00:00
-- url     : https://prove2.me/submissions/73e5b0ed-247b-4006-984f-f4e8d534ac17

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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

private theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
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
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem hasDerivAt_signedMoment_away (q : ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (signedMoment q) ((q-1)*|x|^(q-2)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := ((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_id x).neg).neg
    simp only [Function.comp_apply,id_eq,neg_mul,one_mul,mul_neg,mul_one,neg_neg,
      show q-1-1=q-2 by ring] at H
    rw [abs_of_neg h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)
  · have H := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx)
    rw [show q-1-1=q-2 by ring] at H
    rw [abs_of_pos h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_pos (show (0:ℝ)≤y from hy.le)

noncomputable def momentRayValue {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*moment q (x i+t*y i)

noncomputable def momentRaySlope {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*(q*signedMoment q (x i+t*y i)*y i)

noncomputable def momentRayCurvature {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*|x i+t*y i|^(q-2)*(y i)^2

theorem hasDerivAt_momentRayValue {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w x y : ι → ℝ) (t : ℝ) :
    HasDerivAt (momentRayValue q w x y) (momentRaySlope q w x y t) t := by
  apply HasDerivAt.fun_sum (u:=Finset.univ)
  intro i _
  have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
  exact ((hasDerivAt_moment hq _).comp t ha).const_mul (w i)

theorem hasDerivAt_momentRaySlope {ι : Type*} [Fintype ι] {q : ℝ}
    (w x y : ι → ℝ) {t : ℝ} (hne : ∀ i,x i+t*y i≠0) :
    HasDerivAt (momentRaySlope q w x y) (q*(q-1)*momentRayCurvature q w x y t) t := by
  have H (i : ι) :
      HasDerivAt (fun d : ℝ => w i*(q*signedMoment q (x i+d*y i)*y i))
        (q*(q-1)*(w i*|x i+t*y i|^(q-2)*(y i)^2)) t := by
    have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
    have J := ((((hasDerivAt_signedMoment_away q (hne i)).comp t ha).const_mul q).mul_const (y i)).const_mul (w i)
    convert J using 1 <;> first | rfl | ring
  unfold momentRaySlope momentRayCurvature
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)

theorem momentRay_deficit_taylor {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*B/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  refine taylor_lower_of_derivatives
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (ddf:=fun t => q*(q-1)*momentRayCurvature q a x y t-q*(q-1)*momentRayCurvature q w v z t)
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) ?_
  intro t ht
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (hcurv t ht) (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le))

theorem momentRay_deficit_taylor_linear {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B E : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B-E*t≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*(B-E/3)/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  let C := q*(q-1)
  have hC : 0≤C := mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)
  have lower (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      C*B-(C*E)*t≤C*momentRayCurvature q a x y t-C*momentRayCurvature q w v z t := by
    have H := mul_le_mul_of_nonneg_left (hcurv t ht) hC
    linarith only [H]
  have H := taylor_lower_of_linear_curvature
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) lower
  simp only [C,Pi.sub_apply] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def CornerChart.diag (f : CornerChart) (i : Fin 4) : ℚ := f.offsets i+f.horizontal i+f.vertical i

def CornerChart.diagonalLower (f : CornerChart) (d : ℚ) (i : Fin 4) : ℚ :=
  1-d*(max 0 (f.diag i*f.horizontal i)+max 0 (f.diag i*f.vertical i))

def CornerChart.diagonalGram (f : CornerChart) (p : CornerProfile) (d : ℚ) (s t : Fin 4 → ℚ) : ℚ :=
  ∑ i, (p.weight i/f.diagonalLower d i)*s i*t i

def CornerChart.diagonalMatrix (f : CornerChart) (p : CornerProfile) (d : ℚ) : ℚ × ℚ × ℚ :=
  ⟨p.horizontal-f.diagonalGram p d f.horizontal f.horizontal,
   -f.diagonalGram p d f.horizontal f.vertical,
   p.vertical-f.diagonalGram p d f.vertical f.vertical⟩

def CornerChart.DiagonalValid (f : CornerChart) (p : CornerProfile) (d : ℚ) : Prop :=
  let M := f.diagonalMatrix p d
  p.Nonneg ∧ (∀ i,|f.diag i|=1) ∧ (∀ i,0<f.diagonalLower d i) ∧
    (∑ i,p.weight i)=p.constant+p.horizontal+p.vertical ∧
    (∑ i,p.weight i*f.diag i*f.horizontal i)=p.horizontal ∧
    (∑ i,p.weight i*f.diag i*f.vertical i)=p.vertical ∧ 0<M.1 ∧ M.2.1^2≤M.1*M.2.2

instance (f : CornerChart) (p : CornerProfile) (d : ℚ) : Decidable (f.DiagonalValid p d) := by
  unfold CornerChart.DiagonalValid
  infer_instance

private theorem quadratic_nonnegative {A B C : ℝ} (ha : 0<A) (hD : B^2≤A*C) (u v : ℝ) :
    0≤A*u^2+2*B*u*v+C*v^2 := by
  have h := add_nonneg (sq_nonneg (A*u+B*v)) (mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg v))
  rw [show (A*u+B*v)^2+(A*C-B^2)*v^2=A*(A*u^2+2*B*u*v+C*v^2) by ring] at h
  exact (mul_nonneg_iff_of_pos_left ha).mp h

private theorem matrix_difference {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (H : f.DiagonalValid p d) (s t : ℝ) :
    (∑ i,(p.weight i:ℝ)/(f.diagonalLower d i:ℝ)*((f.horizontal i:ℝ)*s+(f.vertical i:ℝ)*t)^2)
      ≤ (p.horizontal:ℝ)*s^2+(p.vertical:ℝ)*t^2 := by
  have hA : (0:ℝ)<(f.diagonalMatrix p d).1 := by exact_mod_cast H.2.2.2.2.2.2.1
  have hD : (((f.diagonalMatrix p d).2.1:ℚ):ℝ)^2≤
      ((f.diagonalMatrix p d).1:ℝ)*((f.diagonalMatrix p d).2.2:ℝ) := by
    exact_mod_cast H.2.2.2.2.2.2.2
  have P := quadratic_nonnegative hA hD s t
  simp only [CornerChart.diagonalMatrix,CornerChart.diagonalGram,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div] at P
  rw [←sub_nonneg]
  convert P using 1
  simp only [Fin.sum_univ_four]
  ring

private theorem directional_loss {d u a : ℝ} (hl : -d≤u) (hh : u≤0) :
    -(d*max 0 a)≤a*u := by
  calc
    _ = (-d)*max 0 a := by ring
    _ ≤ u*max 0 a := mul_le_mul_of_nonneg_right hl (le_max_left _ _)
    _ ≤ u*a := mul_le_mul_of_nonpos_left (le_max_right _ _) hh
    _ = _ := mul_comm _ _

private theorem row_lower {f : CornerChart} {d : ℚ} {i : Fin 4}
    (habs : |(f.diag i:ℝ)|=1) (hd : 0≤d) {u v t : ℝ}
    (hu : -(d:ℝ)≤u ∧ u≤0) (hv : -(d:ℝ)≤v ∧ v≤0) (ht : t∈Icc (0:ℝ) 1) :
    (f.diagonalLower d i:ℝ)≤|(f.diag i:ℝ)+t*((f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v)| := by
  let x : ℝ := f.diag i
  let a : ℝ := f.horizontal i
  let b : ℝ := f.vertical i
  let m : ℝ := (d:ℝ)*(max 0 (x*a)+max 0 (x*b))
  have hm : 0≤m := mul_nonneg (by exact_mod_cast hd) (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have h₀ := directional_loss hu.1 hu.2 (a:=x*a)
  have h₁ := directional_loss hv.1 hv.2 (a:=x*b)
  have h₂ : -m≤x*(a*u+b*v) := by dsimp [m]; linarith only [h₀,h₁]
  have h₃ := (mul_le_mul_of_nonpos_right ht.2 (neg_nonpos.mpr hm)).trans
    (mul_le_mul_of_nonneg_left h₂ ht.1)
  change |x|=1 at habs
  have hx : x^2=1 := by rw [←sq_abs,habs]; norm_num
  have h₄ : 1-m≤x*(x+t*(a*u+b*v)) := by nlinarith only [hx,h₃]
  have h₅ : (f.diagonalLower d i:ℝ)=1-m := by
    unfold CornerChart.diagonalLower m
    push_cast
    rfl
  rw [h₅]
  calc
    _ ≤ x*(x+t*(a*u+b*v)) := h₄
    _ ≤ |x*(x+t*(a*u+b*v))| := le_abs_self _
    _ = _ := by rw [abs_mul,habs,one_mul]

private theorem inner_curvature_bound {q : ℝ} (hq : 1<q) (hq₂ : q≤2)
    {m a : ℝ} (hm : 0<m) (hm₁ : m≤1) (h : m≤|a|) : |a|^(q-2)≤1/m := by
  calc
    _ ≤ m^(q-2) := Real.rpow_le_rpow_of_nonpos hm h (sub_nonpos.mpr hq₂)
    _ ≤ m^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by linarith only [hq])
    _ = _ := by rw [Real.rpow_neg_one,one_div]

private theorem outer_point_bounds {d u t : ℝ} (hd : d<1)
    (hu : -d≤u ∧ u≤0) (ht : t∈Icc (0:ℝ) 1) : 0<1+t*u ∧ 1+t*u≤1 := by
  have h₁ := mul_le_mul_of_nonpos_right ht.2 hu.2
  have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.1 hu.2
  constructor <;> linarith only [hd,hu.1,h₁,h₂]

theorem cornerDiagonal_sound {q x y : ℝ} {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1) (H : f.DiagonalValid p d)
    (hx : 1-(d:ℝ)≤x ∧ x≤1) (hy : 1-(d:ℝ)≤y ∧ y≤1) : f.residual p q x y≤0 := by
  let u := x-1
  let v := y-1
  let a : Fin 2 → ℝ := ![(p.horizontal:ℝ),(p.vertical:ℝ)]
  let ones : Fin 2 → ℝ := fun _ => 1
  let direction : Fin 2 → ℝ := ![u,v]
  let w : Fin 4 → ℝ := fun i => p.weight i
  let b : Fin 4 → ℝ := fun i => f.diag i
  let z : Fin 4 → ℝ := fun i => (f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v
  let m : Fin 4 → ℝ := fun i => f.diagonalLower d i
  have hu : -(d:ℝ)≤u ∧ u≤0 := by dsimp [u]; constructor <;> linarith only [hx.1,hx.2]
  have hv : -(d:ℝ)≤v ∧ v≤0 := by dsimp [v]; constructor <;> linarith only [hy.1,hy.2]
  have hd' : (d:ℝ)<1 := by exact_mod_cast hd₁
  have hb (i : Fin 4) : |b i|=1 := by dsimp [b]; exact_mod_cast H.2.1 i
  have hM (i : Fin 4) : 0<m i := by dsimp [m]; exact_mod_cast H.2.2.1 i
  have hM₁ (i : Fin 4) : m i≤1 := by
    have h := mul_nonneg hd (add_nonneg (le_max_left 0 (f.diag i*f.horizontal i))
      (le_max_left 0 (f.diag i*f.vertical i)))
    dsimp [m]
    exact_mod_cast (sub_le_self 1 h : f.diagonalLower d i≤1)
  have hA (i : Fin 2) : 0≤a i := by
    fin_cases i
    · change (0:ℝ)≤(p.horizontal:ℝ)
      exact_mod_cast H.1.2.1
    · change (0:ℝ)≤(p.vertical:ℝ)
      exact_mod_cast H.1.2.2
  have hw (i : Fin 4) : 0≤w i := by dsimp [w]; exact_mod_cast H.1.1 i
  have hSides (i : Fin 2) : -(d:ℝ)≤direction i ∧ direction i≤0 := by
    fin_cases i
    · exact hu
    · exact hv
  have hOuter (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 2) :
      0<ones i+t*direction i ∧ ones i+t*direction i≤1 :=
    outer_point_bounds hd' (hSides i) ht
  have hInner (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 4) : m i≤|b i+t*z i| :=
    row_lower (hb i) hd hu hv ht
  have hCurv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      0≤momentRayCurvature q a ones direction t-momentRayCurvature q w b z t := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ i,w i/m i*(z i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [div_eq_mul_inv]
        have h := inner_curvature_bound hq hq₂ (hM i) (hM₁ i) (hInner t ht i)
        rw [one_div] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hw i)) (sq_nonneg _)
      _ ≤ (p.horizontal:ℝ)*u^2+(p.vertical:ℝ)*v^2 := matrix_difference H u v
      _ = ∑ i,a i*(direction i)^2 := by rw [Fin.sum_univ_two]; rfl
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl,hh⟩ := hOuter t ht i
        have h : (1:ℝ)≤|ones i+t*direction i|^(q-2) := by
          rw [abs_of_pos hl,←Real.rpow_zero (ones i+t*direction i)]
          exact Real.rpow_le_rpow_of_exponent_ge hl hh (sub_nonpos.mpr hq₂)
        have hwq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hA i)) (sq_nonneg (direction i))
        simpa only [mul_one] using hwq
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∀ i,ones i+t*direction i≠0) ∧ (∀ i,b i+t*z i≠0) :=
    ⟨fun i => (hOuter t ht i).1.ne',fun i => abs_pos.mp ((hM i).trans_le (hInner t ht i))⟩
  have hT := momentRay_deficit_taylor hq a ones direction w b z hz hCurv
  have hMoment (i : Fin 4) : moment q (b i)=1 := by unfold moment; rw [hb,Real.one_rpow]
  have hSigned (i : Fin 4) : signedMoment q (b i)=b i := by
    rcases le_total 0 (b i) with h | h
    · have hB : b i=1 := by simpa only [abs_of_nonneg h] using hb i
      rw [hB]
      norm_num [signedMoment]
    · have hB : b i= -1 := by have J := hb i; rw [abs_of_nonpos h] at J; linarith only [J]
      rw [hB]
      norm_num [signedMoment]
  have hMass : (∑ i,w i)=(p.constant:ℝ)+(p.horizontal:ℝ)+(p.vertical:ℝ) := by
    dsimp [w]
    exact_mod_cast H.2.2.2.1
  have gX : (∑ i,w i*b i*(f.horizontal i:ℝ))=(p.horizontal:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.1
  have gY : (∑ i,w i*b i*(f.vertical i:ℝ))=(p.vertical:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.2.1
  have hStart : momentRayValue q a ones direction 0-momentRayValue q w b z 0= -(p.constant:ℝ) := by
    simp only [momentRayValue,zero_mul,add_zero,hMoment,mul_one,hMass]
    rw [Fin.sum_univ_two]
    simp [a,ones,moment]
  have hSlope : momentRaySlope q a ones direction 0=momentRaySlope q w b z 0 := by
    simp only [momentRaySlope,zero_mul,add_zero,hSigned]
    have hOut : (∑ i,a i*(q*signedMoment q (ones i)*direction i))=q*((p.horizontal:ℝ)*u+(p.vertical:ℝ)*v) := by
      rw [Fin.sum_univ_two]
      simp [a,ones,direction,signedMoment]
      ring
    rw [hOut,←gX,←gY]
    simp only [Fin.sum_univ_four,z]
    ring
  have hIn (i : Fin 4) : b i+z i=(f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y := by
    dsimp [b,z,u,v,CornerChart.diag]
    push_cast
    ring
  have hEnd : momentRayValue q a ones direction 1=(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y := by
    simp only [momentRayValue,Fin.sum_univ_two,one_mul]
    dsimp [a,ones,direction,u,v]
    rw [show (1:ℝ)+(x-1)=x by ring,show (1:ℝ)+(y-1)=y by ring]
  rw [hStart,hSlope,sub_self,hEnd] at hT
  simp only [momentRayValue,one_mul,hIn,w,mul_zero,zero_div,add_zero] at hT
  unfold CornerChart.residual
  linarith only [hT]

def RayRectangle.Diagonal (D : RayRectangle) (d : ℚ) : Prop :=
  1-d≤D.horizontal.lo ∧ D.horizontal.hi≤1 ∧ 1-d≤D.vertical.lo ∧ D.vertical.hi≤1

instance (D : RayRectangle) (d : ℚ) : Decidable (D.Diagonal d) := by
  unfold RayRectangle.Diagonal
  infer_instance

theorem cornerCheck_diagonal {f : CornerChart} {ps : List CornerProfile} {q : ℝ} {d : ℚ}
    (rect : RayRectangle) (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1)
    (hr : rect.Diagonal d) (H : ps.Forall (fun p => f.DiagonalValid p d)) : CornerCheck f ps q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hp
  have h₀ : 1-(d:ℝ)≤rect.horizontal.lo := by exact_mod_cast hr.1
  have h₁ : (rect.horizontal.hi:ℝ)≤1 := by exact_mod_cast hr.2.1
  have h₂ : 1-(d:ℝ)≤rect.vertical.lo := by exact_mod_cast hr.2.2.1
  have h₃ : (rect.vertical.hi:ℝ)≤1 := by exact_mod_cast hr.2.2.2
  exact cornerDiagonal_sound hq hq₂ hd hd₁ (List.forall_iff_forall_mem.mp H p hp)
    ⟨h₀.trans hx.1,hx.2.trans h₁⟩ ⟨h₂.trans hy.1,hy.2.trans h₃⟩


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfDirectBox11Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(431/500:ℚ), (18/125:ℚ), (-3/500:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)] ![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)] ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)] ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def diagRadius : ℚ := (1/128:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3/500:ℚ) (3009213832,3009213835) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1003/500:ℚ) (30142771737347,30142771737574) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11/50:ℚ) (907328615131,907328615149) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (7/25:ℚ) (1329738401284,1329738401305) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (43/25:ℚ) (23621297869805,23621297869944) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3/40:ℚ) (164821661155,164821661162) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37/40:ℚ) (8837632051294,8837632051304) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (43/40:ℚ) (11214534157103,11214534157115) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (289/1000:ℚ) (1398116292684,1398116292706) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (211/1000:ℚ) (849205954219,849205954236) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (711/1000:ℚ) (5823966550019,5823966550044) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (789/1000:ℚ) (6868642450593,6868642450613) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (217/500:ℚ) (2663390308759,2663390308786) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (283/500:ℚ) (4057171000754,4057171000782) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (717/500:ℚ) (17706166116210,17706166116281) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (509/2000:ℚ) (1142976834017,1142976834036) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (491/2000:ℚ) (1079579165200,1079579165220) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (2509/2000:ℚ) (14324263864760,14324263864797) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (937/2000:ℚ) (3006678946618,3006678946646) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1063/2000:ℚ) (3672256215505,3672256215533) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (63/2000:ℚ) (41675281309,41675281314) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1937/2000:ℚ) (9505356875832,9505356875839) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def pw27 := cornerPower qLo qHi (503/1000:ℚ) (3365088165885,3365088165912) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (497/1000:ℚ) (3301689758208,3301689758236) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw27,pw28,pw28,pw27]⟩

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_leaf box_0011 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw29 := cornerPower qLo qHi (18/125:ℚ) (463485456077,463485456090) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (232/125:ℚ) (26649312769387,26649312769566) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw29,pw29,pw30,pw29]⟩

private def pw31 := cornerPower qLo qHi (179/500:ℚ) (1963004640640,1963004640664) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (71/500:ℚ) (453324106698,453324106711) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (821/500:ℚ) (21946151393861,21946151393980) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw31,pw32,pw33,pw32]⟩

private def gap3Cap : ℚ := pw3.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw34 := cornerPower qLo qHi (647/2000:ℚ) (1671741489966,1671741489989) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (353/2000:ℚ) (639909579203,639909579218) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2353/2000:ℚ) (12938548684385,12938548684410) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw34,pw35,pw36,pw34]⟩

private def pw37 := cornerPower qLo qHi (43/80:ℚ) (3738178052368,3738178052396) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (37/80:ℚ) (2945877350429,2945877350456) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (77/80:ℚ) (9412192318082,9412192318089) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (3/80:ℚ) (54940553717,54940553722) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw37,pw38,pw39,pw40]⟩

private def gap4Cap : ℚ := pw15.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half false true

private def pw41 := cornerPower qLo qHi (143/250:ℚ) (4125549507491,4125549507518) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (107/250:ℚ) (2605266736191,2605266736217) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (357/250:ℚ) (17588888936347,17588888936417) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw41,pw42,pw43,pw42]⟩

private def gap5Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw44 := cornerPower qLo qHi (541/1000:ℚ) (3776832026211,3776832026239) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (709/1000:ℚ) (5798022327292,5798022327316) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1291/1000:ℚ) (14990424601130,14990424601174) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw44,pw45,pw44,pw46]⟩

private def pw47 := cornerPower qLo qHi (1151/2000:ℚ) (4165631444277,4165631444304) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1349/2000:ℚ) (5357261060530,5357261060555) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (151/2000:ℚ) (166566628231,166566628238) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1651/2000:ℚ) (7379037051853,7379037051871) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap6Cap : ℚ := pw51.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt13 pt6 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw52 := cornerPower qLo qHi (81/125:ℚ) (5027515869175,5027515869202) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (213/250:ℚ) (7757992692173,7757992692189) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (287/250:ℚ) (12445307876198,12445307876219) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw52,pw53,pw52,pw54]⟩

private def pw55 := cornerPower qLo qHi (273/400:ℚ) (5458319211525,5458319211550) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (327/400:ℚ) (7266016560465,7266016560483) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (73/400:ℚ) (674728957301,674728957316) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw55,pw56,pw57,pw55]⟩

private def pw58 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw58.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw58 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw59 := cornerPower qLo qHi (1943/4000:ℚ) (3184022015801,3184022015829) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (2057/4000:ℚ) (3485154992043,3485154992071) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (1057/4000:ℚ) (1213152626047,1213152626067) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (2943/4000:ℚ) (6148546710109,6148546710132) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (2371/4000:ℚ) (4365258271694,4365258271721) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2629/4000:ℚ) (5141736632929,5141736632955) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (629/4000:ℚ) (532876188206,532876188220) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw63,pw64,pw65,pw63]⟩

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw58.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw58 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def pw66 := cornerPower qLo qHi (61/100:ℚ) (4568312856218,4568312856245) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (16/25:ℚ) (4929496094551,4929496094578) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (39/100:ℚ) (2248292112693,2248292112719) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (9/25:ℚ) (1980414521008,1980414521033) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw66,pw67,pw68,pw69]⟩

private def gap9Cap : ℚ := pw51.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw51 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_leaf box_100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt18 pt7 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw70 := cornerPower qLo qHi (2799/4000:ℚ) (5678587503023,5678587503048) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (3201/4000:ℚ) (7024514870743,7024514870763) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (201/4000:ℚ) (87367391881,87367391887) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1799/4000:ℚ) (2818203312136,2818203312163) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw70,pw71,pw72,pw73]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def pw74 := cornerPower qLo qHi (717/1000:ℚ) (5902055372090,5902055372114) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (783/1000:ℚ) (6786039398008,6786039398028) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (283/1000:ℚ) (1352390333583,1352390333604) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (217/1000:ℚ) (887796769585,887796769602) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw74,pw75,pw76,pw77]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw78 := cornerPower qLo qHi (431/500:ℚ) (7902808071886,7902808071901) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (569/500:ℚ) (12273922594231,12273922594251) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw78,pw79,pw78,pw78]⟩

private def pw80 := cornerPower qLo qHi (1793/2000:ℚ) (8409961258222,8409961258235) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (2207/2000:ℚ) (11689408908483,11689408908499) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (793/2000:ℚ) (2307971939664,2307971939690) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw80,pw81,pw82,pw82]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt22 pt16 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw83 := cornerPower qLo qHi (731/800:ℚ) (8667879836691,8667879836702) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (869/800:ℚ) (11401116119386,11401116119399) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (131/800:ℚ) (568207343014,568207343028) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw83,pw84,pw85,pw85]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw86 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3227/4000:ℚ) (7115161647109,7115161647128) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3773/4000:ℚ) (9115583035009,9115583035017) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (227/4000:ℚ) (105945526309,105945526315) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1227/4000:ℚ) (1536642324042,1536642324065) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw86,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (103/125:ℚ) (7357796688904,7357796688922) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (463/500:ℚ) (8852779882419,8852779882429) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (22/125:ℚ) (637038780320,637038780335) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (37/500:ℚ) (161352121043,161352121050) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw7,pw86,![pw91,pw92,pw93,pw94]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt25 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw95 := cornerPower qLo qHi (931/1000:ℚ) (8928662533079,8928662533089) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (1069/1000:ℚ) (11115489073838,11115489073849) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (69/1000:ℚ) (144417343194,144417343201) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw95,pw96,pw97,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap11Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw98.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def pw99 := cornerPower qLo qHi (2081/4000:ℚ) (3549823848134,3549823848162) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1919/4000:ℚ) (3121912383427,3121912383455) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2919/4000:ℚ) (6069264788067,6069264788091) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1081/4000:ℚ) (1257100349222,1257100349243) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (2509/4000:ℚ) (4774754621595,4774754621622) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (2491/4000:ℚ) (4720575901388,4720575901415) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (509/4000:ℚ) (380992278004,380992278016) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw103,pw104,pw104,pw105]⟩

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_leaf box_110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt19 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_110001 : RayRectangle := box_11000.half false true

private def pw106 := cornerPower qLo qHi (1289/2000:ℚ) (4984544584048,4984544584074) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1211/2000:ℚ) (4515013927429,4515013927456) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1711/2000:ℚ) (7808565609439,7808565609455) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (211/2000:ℚ) (283068651405,283068651415) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw106,pw107,pw108,pw109]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt11 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def pw110 := cornerPower qLo qHi (2937/4000:ℚ) (6128690638072,6128690638095) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3063/4000:ℚ) (6550617639457,6550617639479) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (2063/4000:ℚ) (3501281051226,3501281051253) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (63/4000:ℚ) (13891760435,13891760439) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw110,pw111,pw112,pw113]⟩

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_leaf box_110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt21 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_110011 : RayRectangle := box_11001.half false true

private def pw114 := cornerPower qLo qHi (1503/2000:ℚ) (6358462197850,6358462197872) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1497/2000:ℚ) (6318277963293,6318277963316) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (497/2000:ℚ) (1100563252735,1100563252754) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw114,pw115,pw115,pw116]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw117 := cornerPower qLo qHi (679/1000:ℚ) (5414020513938,5414020513964) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (571/1000:ℚ) (4114123813533,4114123813561) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1321/1000:ℚ) (15546278093635,15546278093684) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw117,pw118,pw119,pw118]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt30 pt12 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw120 := cornerPower qLo qHi (393/500:ℚ) (6827294817668,6827294817688) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (357/500:ℚ) (5862962978802,5862962978826) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (607/500:ℚ) (13598263747077,13598263747108) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw120,pw121,pw122,pw121]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt32 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw123 := cornerPower qLo qHi (1161/1600:ℚ) (6014979048937,6014979048961) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1239/1600:ℚ) (6667945052407,6667945052429) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (639/1600:ℚ) (2334552450014,2334552450040) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (161/1600:ℚ) (262619057757,262619057767) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw51,pw3,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (6661/8000:ℚ) (7480236965650,7480236965667) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (7339/8000:ℚ) (8722445048843,8722445048854) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (2339/8000:ℚ) (1424082990047,1424082990069) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (339/8000:ℚ) (66683805277,66683805282) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw51,pw86,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap12Cap : ℚ := pw131.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt26 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw132 := cornerPower qLo qHi (673/800:ℚ) (7603421432634,7603421432651) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (727/800:ℚ) (8592825059709,8592825059720) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (327/800:ℚ) (2422005520153,2422005520179) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (127/800:ℚ) (540955126672,540955126685) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw86,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw136.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw136 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt31 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw137 := cornerPower qLo qHi (7517/8000:ℚ) (9060120981722,9060120981731) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (8483/8000:ℚ) (10973680742415,10973680742424) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1483/8000:ℚ) (691653442018,691653442034) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw51,pw0,![pw137,pw138,pw139,pw139]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw140 := cornerPower qLo qHi (3793/4000:ℚ) (9192287199936,9192287199945) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (4207/4000:ℚ) (10832545542612,10832545542621) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (1207/4000:ℚ) (1497133229100,1497133229122) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw140,pw141,pw142,pw142]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt38 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw143 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3151/4000:ℚ) (6851403073096,6851403073117) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (3349/4000:ℚ) (7546200072481,7546200072499) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1849/4000:ℚ) (2943353908861,2943353908888) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (349/4000:ℚ) (209485002356,209485002365) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (161/200:ℚ) (7090714559488,7090714559508) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (41/50:ℚ) (7301266285538,7301266285556) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (139/200:ℚ) (5617613305085,5617613305110) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (8/25:ℚ) (1643165364849,1643165364872) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw143,![pw148,pw149,pw150,pw151]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt40 pt32 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw152 := cornerPower qLo qHi (1717/2000:ℚ) (7852010277806,7852010277822) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1783/2000:ℚ) (8335740885368,8335740885382) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (1283/2000:ℚ) (4947820517837,4947820517864) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (783/2000:ℚ) (2262013132667,2262013132693) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw86,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap15Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw156.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw156 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt37 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw157 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3579/4000:ℚ) (8383956510185,8383956510198) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (3921/4000:ℚ) (9688783101419,9688783101424) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1421/4000:ℚ) (1939158828957,1939158828981) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (921/4000:ℚ) (975237392577,975237392596) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw157,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (6799/8000:ℚ) (7727346913540,7727346913557) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (7201/8000:ℚ) (8463922723174,8463922723187) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (4201/8000:ℚ) (3602689724001,3602689724029) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2201/8000:ℚ) (1293231145193,1293231145214) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw162,pw86,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (7227/8000:ℚ) (8512410176885,8512410176897) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (7773/8000:ℚ) (9554014096333,9554014096339) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3773/8000:ℚ) (3038527678334,3038527678362) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2773/8000:ℚ) (1865070139076,1865070139100) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw162,pw157,![pw167,pw168,pw169,pw170]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw58.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw58 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw98.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_leaf box_11101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw171 := cornerPower qLo qHi (114/125:ℚ) (8641583265345,8641583265356) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (963/1000:ℚ) (9419943091237,9419943091244) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (147/250:ℚ) (4309944820673,4309944820700) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (463/1000:ℚ) (2950926627471,2950926627498) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw157,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap18Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw175.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw175 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_leaf box_11101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw176 := cornerPower qLo qHi (1531/1600:ℚ) (9325158508655,9325158508662) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1669/1600:ℚ) (10692085760042,10692085760050) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (669/1600:ℚ) (2510639890691,2510639890717) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw162,pw0,![pw176,pw177,pw178,pw178]⟩

private def pw179 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw179.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw179 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_leaf box_11101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt39 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw180 := cornerPower qLo qHi (1931/2000:ℚ) (9458732263074,9458732263080) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2069/2000:ℚ) (10552303706994,10552303707001) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1069/2000:ℚ) (3705163024613,3705163024641) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw180,pw181,pw182,pw182]⟩

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_leaf box_11101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw183 := cornerPower qLo qHi (123/160:ℚ) (6591339965679,6591339965700) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (117/160:ℚ) (6089049656885,6089049656909) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (157/160:ℚ) (9704453531602,9704453531607) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (77/160:ℚ) (3137397439359,3137397439386) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw86,pw3,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (3289/4000:ℚ) (7333044838086,7333044838104) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (3211/4000:ℚ) (7059328245414,7059328245434) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (3711/4000:ℚ) (8879311617042,8879311617052) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2211/4000:ℚ) (3907668605246,3907668605274) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw86,pw143,![pw187,pw188,pw189,pw190]⟩

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt41 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw191 := cornerPower qLo qHi (3503/4000:ℚ) (8103538356278,8103538356293) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (3497/4000:ℚ) (8081550285648,8081550285662) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (2497/4000:ℚ) (4738610116535,4738610116561) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw191,pw192,pw192,pw193]⟩

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw194 := cornerPower qLo qHi (1679/2000:ℚ) (7578367458134,7578367458151) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (1571/2000:ℚ) (6820412506746,6820412506767) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2321/2000:ℚ) (12660770321692,12660770321715) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw143,![pw194,pw195,pw196,pw195]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt50 pt34 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw197 := cornerPower qLo qHi (893/1000:ℚ) (8357981497207,8357981497220) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (857/1000:ℚ) (7830276823359,7830276823375) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1107/1000:ℚ) (11748226842845,11748226842861) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw86,![pw197,pw198,pw199,pw198]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw200 := cornerPower qLo qHi (6937/8000:ℚ) (7977408439506,7977408439521) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7063/8000:ℚ) (8208282431275,8208282431289) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (6063/8000:ℚ) (6444165437222,6444165437244) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4063/8000:ℚ) (3416926349956,3416926349983) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw143,pw86,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (1473/1600:ℚ) (8771472943847,8771472943857) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (1527/1600:ℚ) (9286572674046,9286572674053) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1127/1600:ℚ) (5738190229664,5738190229689) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (927/1600:ℚ) (4210174484904,4210174484932) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw143,pw157,![pw204,pw205,pw206,pw207]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt46 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw208 := cornerPower qLo qHi (3717/4000:ℚ) (8902076418317,8902076418327) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (3783/4000:ℚ) (9153905465683,9153905465691) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (3283/4000:ℚ) (7311853476336,7311853476354) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2783/4000:ℚ) (5627224653572,5627224653597) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw86,pw157,![pw208,pw209,pw210,pw211]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt51 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw212 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (751/800:ℚ) (9046752313041,9046752313050) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (799/800:ℚ) (9980195213302,9980195213305) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (449/800:ℚ) (4003337710790,4003337710818) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (399/800:ℚ) (3320134973581,3320134973608) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw212,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (7579/8000:ℚ) (9178846851233,9178846851242) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (7921/8000:ℚ) (9843937627753,9843937627758) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (5421/8000:ℚ) (5396653928479,5396653928504) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4921/8000:ℚ) (4629295117341,4629295117368) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw143,pw212,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw179.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw179 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt57 pt55 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw222 := cornerPower qLo qHi (7793/8000:ℚ) (9593005851911,9593005851917) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (8207/8000:ℚ) (10413201722972,10413201722977) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (5207/8000:ℚ) (5062915451758,5062915451784) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw143,pw0,![pw222,pw223,pw224,pw224]⟩

private def pw225 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw225.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw225 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_leaf box_111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt48 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw226 := cornerPower qLo qHi (239/250:ℚ) (9311646750145,9311646750152) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1963/2000:ℚ) (9708372599389,9708372599394) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (397/500:ℚ) (6937759695174,6937759695194) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1463/2000:ℚ) (6092349445041,6092349445064) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw86,pw212,![pw226,pw227,pw228,pw229]⟩

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt58 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def box_1111101110 : RayRectangle := box_111110111.half false false

private def pw230 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (15227/16000:ℚ) (9245158796911,9245158796919) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (15773/16000:ℚ) (9776068387188,9776068387193) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (11773/16000:ℚ) (6149374560780,6149374560803) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (10773/16000:ℚ) (5342319714568,5342319714593) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw230,pw212,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (3131/3200:ℚ) (9660404277201,9660404277206) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (3269/3200:ℚ) (10343906495517,10343906495522) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (2269/3200:ℚ) (5798832437033,5798832437057) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw230,pw0,![pw235,pw236,pw237,pw237]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw156.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw156 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101110 : CornerCheck form profiles criticalQ box_1111101110 :=
  cornerCheck_leaf box_1111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111101111 : RayRectangle := box_111110111.half false true

private def pw238 := cornerPower qLo qHi (3931/4000:ℚ) (9727976696689,9727976696694) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (4069/4000:ℚ) (10274782175244,10274782175249) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (3069/4000:ℚ) (6570967159830,6570967159852) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw86,pw0,![pw238,pw239,pw240,pw240]⟩

private def pw241 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw241.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw241 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101111 : CornerCheck form profiles criticalQ box_1111101111 :=
  cornerCheck_leaf box_1111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_split box_111110111 false check_1111101110 check_1111101111

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw242 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (361/400:ℚ) (8499345807479,8499345807491) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (91/100:ℚ) (8611566165170,8611566165182) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (339/400:ℚ) (7693148755948,7693148755965) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (33/50:ℚ) (5175876495101,5175876495127) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw86,pw242,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (283/320:ℚ) (8230397028285,8230397028299) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (277/320:ℚ) (7955547413956,7955547413971) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (317/320:ℚ) (9851817731923,9851817731927) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (237/320:ℚ) (6213242478511,6213242478534) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw157,pw86,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (7289/8000:ℚ) (8628446040826,8628446040837) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (7211/8000:ℚ) (8482559645569,8482559645582) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (7711/8000:ℚ) (9433512609259,9433512609266) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (6211/8000:ℚ) (6695261077361,6695261077382) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw157,pw242,![pw251,pw252,pw253,pw254]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw98.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw98 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt64 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw255 := cornerPower qLo qHi (7503/8000:ℚ) (9033390931481,9033390931490) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (7497/8000:ℚ) (9021944120805,9021944120815) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (6497/8000:ℚ) (7190443093052,7190443093071) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw255,pw256,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw258.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw258 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt56 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw259 := cornerPower qLo qHi (3679/4000:ℚ) (8758263149760,8758263149771) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3571/4000:ℚ) (8354273209828,8354273209841) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4321/4000:ℚ) (11301464331947,11301464331959) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw242,![pw259,pw260,pw261,pw260]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt66 pt53 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw262 := cornerPower qLo qHi (1893/2000:ℚ) (9165413762043,9165413762051) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1857/2000:ℚ) (8890691328553,8890691328563) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (2107/2000:ℚ) (10861127126742,10861127126751) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw157,![pw262,pw263,pw264,pw263]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw265 := cornerPower qLo qHi (14937/16000:ℚ) (8967644965977,8967644965986) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (15063/16000:ℚ) (9087836393054,9087836393063) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (14063/16000:ℚ) (8150336172032,8150336172046) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (12063/16000:ℚ) (6391181071571,6391181071594) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw242,pw157,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (3073/3200:ℚ) (9378310380973,9378310380980) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (3127/3200:ℚ) (9640850580258,9640850580264) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2727/3200:ℚ) (7760698880318,7760698880334) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (2527/3200:ℚ) (6878130922045,6878130922065) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw242,pw212,![pw269,pw270,pw271,pw272]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt60 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw273 := cornerPower qLo qHi (7717/8000:ℚ) (9445149361531,9445149361537) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (7783/8000:ℚ) (9573502647668,9573502647673) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (7283/8000:ℚ) (8617191434857,8617191434868) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (6783/8000:ℚ) (7698544742769,7698544742785) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw157,pw212,![pw273,pw274,pw275,pw276]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt67 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def box_11111110100 : RayRectangle := box_1111111010.half true false

private def pw277 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1551/1600:ℚ) (9518971654234,9518971654240) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1599/1600:ℚ) (9990095795353,9990095795356) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1249/1600:ℚ) (6753444351857,6753444351878) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (1199/1600:ℚ) (6329988651255,6329988651278) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw86,pw277,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (15579/16000:ℚ) (9586178064146,9586178064152) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (15921/16000:ℚ) (9921855567596,9921855567600) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (13421/16000:ℚ) (7568533177336,7568533177353) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (12921/16000:ℚ) (7126522633769,7126522633788) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw242,pw277,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap26Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (31/32:ℚ) pw225.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw225 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110100 : CornerCheck form profiles criticalQ box_11111110100 :=
  cornerCheck_leaf box_11111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt73 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11111110101 : RayRectangle := box_1111111010.half true true

private def pw287 := cornerPower qLo qHi (15793/16000:ℚ) (9795722793078,9795722793082) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (16207/16000:ℚ) (10205829062494,10205829062499) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (13207/16000:ℚ) (7378151585618,7378151585636) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw242,pw0,![pw287,pw288,pw289,pw289]⟩

private def pw290 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (1:ℚ) pw290.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110101 : CornerCheck form profiles criticalQ box_11111110101 :=
  cornerCheck_leaf box_11111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt63 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_split box_1111111010 true check_11111110100 check_11111110101

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def box_11111110110 : RayRectangle := box_1111111011.half true false

private def pw291 := cornerPower qLo qHi (489/500:ℚ) (9653558820045,9653558820050) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3963/4000:ℚ) (9853788121568,9853788121572) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (897/1000:ℚ) (8417396644399,8417396644412) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (3463/4000:ℚ) (7957368320363,7957368320378) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw157,pw277,![pw291,pw292,pw293,pw294]⟩

private theorem check_11111110110 : CornerCheck form profiles criticalQ box_11111110110 :=
  cornerCheck_leaf box_11111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt74 pt72 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11111110111 : RayRectangle := box_1111111011.half true true

private def box_111111101110 : RayRectangle := box_11111110111.half false false

private def pw295 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (31227/32000:ℚ) (9619846668862,9619846668868) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (31773/32000:ℚ) (9887800227427,9887800227431) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (27773/32000:ℚ) (7988803156853,7988803156868) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (26773/32000:ℚ) (7537719880686,7537719880704) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw295,pw277,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (6331/6400:ℚ) (9829660871492,9829660871496) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (6469/6400:ℚ) (10171416803290,10171416803294) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (5469/6400:ℚ) (7794555611469,7794555611485) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw295,pw0,![pw300,pw301,pw302,pw302]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (27/32:ℚ) pw258.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw258 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101110 : CornerCheck form profiles criticalQ box_111111101110 :=
  cornerCheck_leaf box_111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_111111101111 : RayRectangle := box_11111110111.half false true

private def pw303 := cornerPower qLo qHi (7931/8000:ℚ) (9863642251033,9863642251037) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (8069/8000:ℚ) (10137047459414,10137047459418) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (7069/8000:ℚ) (8219336984792,8219336984806) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw157,pw0,![pw303,pw304,pw305,pw305]⟩

private def pw306 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (27/32:ℚ) (7/8:ℚ) pw306.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw306 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101111 : CornerCheck form profiles criticalQ box_111111101111 :=
  cornerCheck_leaf box_111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11111110111 : CornerCheck form profiles criticalQ box_11111110111 :=
  cornerCheck_split box_11111110111 false check_111111101110 check_111111101111

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_split box_1111111011 true check_11111110110 check_11111110111

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw307 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (761/800:ℚ) (9238423470345,9238423470353) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (191/200:ℚ) (9296213596405,9296213596412) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (739/800:ℚ) (8818710729617,8818710729628) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (83/100:ℚ) (7442893606107,7442893606125) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw157,pw307,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (603/640:ℚ) (9099313975784,9099313975793) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (597/640:ℚ) (8956228986162,8956228986172) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (637/640:ℚ) (9925806807983,9925806807987) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (557/640:ℚ) (8023936585441,8023936585456) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw212,pw157,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (15289/16000:ℚ) (9304893582815,9304893582822) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (15211/16000:ℚ) (9229766427054,9229766427062) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (15711/16000:ℚ) (9715232373165,9715232373170) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (14211/16000:ℚ) (8286703730487,8286703730500) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw212,pw307,![pw316,pw317,pw318,pw319]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (29/32:ℚ) pw179.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw179 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_leaf box_11111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def pw320 := cornerPower qLo qHi (15503/16000:ℚ) (9512163366031,9512163366037) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (15497/16000:ℚ) (9506329121480,9506329121487) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (14497/16000:ℚ) (8552582736799,8552582736811) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw212,pw212,![pw320,pw321,pw321,pw322]⟩

private def pw323 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (15/16:ℚ) pw323.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw323 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_leaf box_11111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt72 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def box_11111111010 : RayRectangle := box_1111111101.half true false

private def pw324 := cornerPower qLo qHi (7679/8000:ℚ) (9371539406257,9371539406264) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (7571/8000:ℚ) (9163495342077,9163495342085) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (8321/8000:ℚ) (10643388927734,10643388927741) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw307,![pw324,pw325,pw326,pw325]⟩

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_leaf box_11111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt82 pt69 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111011 : RayRectangle := box_1111111101.half true true

private def pw327 := cornerPower qLo qHi (3893/4000:ℚ) (9579352070741,9579352070747) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (3857/4000:ℚ) (9439330323573,9439330323579) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (4107/4000:ℚ) (10427282453758,10427282453764) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw212,![pw327,pw328,pw329,pw328]⟩

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_leaf box_11111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 true check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw330 := cornerPower qLo qHi (30937/32000:ℚ) (9478634506069,9478634506075) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (31063/32000:ℚ) (9539894063704,9539894063710) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (30063/32000:ℚ) (9057733185133,9057733185142) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (28063/32000:ℚ) (8121419894269,8121419894283) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw307,pw212,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (6273/6400:ℚ) (9687314477822,9687314477827) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (6327/6400:ℚ) (9819819289048,9819819289052) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (5927/6400:ℚ) (8854200482407,8854200482418) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (5727/6400:ℚ) (8385348868096,8385348868109) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw307,pw277,![pw334,pw335,pw336,pw337]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_leaf box_111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt76 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw338 := cornerPower qLo qHi (15717/16000:ℚ) (9721113602443,9721113602448) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (15783/16000:ℚ) (9785893769014,9785893769018) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (15283/16000:ℚ) (9299106593007,9299106593014) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (14783/16000:ℚ) (8821547973646,8821547973656) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw212,pw277,![pw338,pw339,pw340,pw341]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_leaf box_111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt87 pt83 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def box_111111111010 : RayRectangle := box_11111111101.half false false

private def box_1111111110100 : RayRectangle := box_111111111010.half true false

private def pw342 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3151/3200:ℚ) (9758391881403,9758391881408) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (3199/3200:ℚ) (9995047444910,9995047444913) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (2849/3200:ℚ) (8318149250324,8318149250337) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (2799/3200:ℚ) (8087961195121,8087961195136) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw157,pw342,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (31579/32000:ℚ) (9792282220411,9792282220415) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (31921/32000:ℚ) (9960899501355,9960899501358) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (29421/32000:ℚ) (8753075598363,8753075598374) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (28921/32000:ℚ) (8518478294017,8518478294029) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw307,pw342,![pw347,pw348,pw349,pw350]⟩

private def pw351 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap32Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (63/64:ℚ) pw290.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110100 : CornerCheck form profiles criticalQ box_1111111110100 :=
  cornerCheck_leaf box_1111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt89 pt87 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111110101 : RayRectangle := box_111111111010.half true true

private def pw352 := cornerPower qLo qHi (31793/32000:ℚ) (9897666892587,9897666892591) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (32207/32000:ℚ) (10102721068919,10102721068923) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (29207/32000:ℚ) (8652380074245,8652380074256) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw307,pw0,![pw352,pw353,pw354,pw354]⟩

private def pw355 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (1:ℚ) pw355.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw355 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110101 : CornerCheck form profiles criticalQ box_1111111110101 :=
  cornerCheck_leaf box_1111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt79 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111111010 : CornerCheck form profiles criticalQ box_111111111010 :=
  cornerCheck_split box_111111111010 true check_1111111110100 check_1111111110101

private def box_111111111011 : RayRectangle := box_11111111101.half false true

private def box_1111111110110 : RayRectangle := box_111111111011.half true false

private def pw356 := cornerPower qLo qHi (989/1000:ℚ) (9826215903767,9826215903771) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (7963/8000:ℚ) (9926794708801,9926794708804) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (1897/2000:ℚ) (9196128632556,9196128632564) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (7463/8000:ℚ) (8957180112813,8957180112823) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw212,pw342,![pw356,pw357,pw358,pw359]⟩

private theorem check_1111111110110 : CornerCheck form profiles criticalQ box_1111111110110 :=
  cornerCheck_leaf box_1111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt90 pt88 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111110111 : RayRectangle := box_111111111011.half true true

private def box_11111111101110 : RayRectangle := box_1111111110111.half false false

private def pw360 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (63227/64000:ℚ) (9809243646501,9809243646505) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (63773/64000:ℚ) (9943841708782,9943841708785) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (59773/64000:ℚ) (8973592914168,8973592914177) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (58773/64000:ℚ) (8736812910179,8736812910190) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw360,pw342,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (12731/12800:ℚ) (9914695424430,9914695424433) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (12869/12800:ℚ) (10085573993114,10085573993117) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (11869/12800:ℚ) (8871965079234,8871965079245) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw360,pw0,![pw365,pw366,pw367,pw367]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (59/64:ℚ) pw323.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw323 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101110 : CornerCheck form profiles criticalQ box_11111111101110 :=
  cornerCheck_leaf box_11111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt91 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111111101111 : RayRectangle := box_1111111110111.half false true

private def pw368 := cornerPower qLo qHi (15931/16000:ℚ) (9931734757162,9931734757166) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (16069/16000:ℚ) (10068437669976,10068437669979) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (15069/16000:ℚ) (9093574516098,9093574516107) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw212,pw0,![pw368,pw369,pw370,pw370]⟩

private def pw371 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (59/64:ℚ) (15/16:ℚ) pw371.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw371 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101111 : CornerCheck form profiles criticalQ box_11111111101111 :=
  cornerCheck_leaf box_11111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt94 pt92 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111111110111 : CornerCheck form profiles criticalQ box_1111111110111 :=
  cornerCheck_split box_1111111110111 false check_11111111101110 check_11111111101111

private theorem check_111111111011 : CornerCheck form profiles criticalQ box_111111111011 :=
  cornerCheck_split box_111111111011 true check_1111111110110 check_1111111110111

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_split box_11111111101 false check_111111111010 check_111111111011

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def pw372 := cornerPower qLo qHi (1243/1280:ℚ) (9545735901013,9545735901019) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (1237/1280:ℚ) (9472807861295,9472807861301) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (1277/1280:ℚ) (9962877914412,9962877914415) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (1197/1280:ℚ) (8991921738085,8991921738094) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw277,pw212,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (31503/32000:ℚ) (9754956154284,9754956154289) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (31497/32000:ℚ) (9752011600736,9752011600741) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (30497/32000:ℚ) (9265857196118,9265857196126) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw277,pw277,![pw376,pw377,pw377,pw378]⟩

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_leaf box_111111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt88 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def box_1111111111010 : RayRectangle := box_111111111101.half true false

private def pw379 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (31289/32000:ℚ) (9650136763098,9650136763103) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (31211/32000:ℚ) (9612035576599,9612035576605) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (31711/32000:ℚ) (9857236653374,9857236653378) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (30211/32000:ℚ) (9128510221373,9128510221382) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw277,pw379,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (15679/16000:ℚ) (9683888008976,9683888008981) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (15571/16000:ℚ) (9578377075323,9578377075329) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (16321/16000:ℚ) (10319843853859,10319843853864) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw0,pw379,![pw384,pw385,pw386,pw385]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (61/64:ℚ) pw225.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw225 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111010 : CornerCheck form profiles criticalQ box_1111111111010 :=
  cornerCheck_leaf box_1111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt98 pt85 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111111111011 : RayRectangle := box_111111111101.half true true

private def pw387 := cornerPower qLo qHi (7893/8000:ℚ) (9788842093842,9788842093846) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (7857/8000:ℚ) (9718172823605,9718172823610) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (8107/8000:ℚ) (10212816493706,10212816493711) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw277,![pw387,pw388,pw389,pw388]⟩

private def pw390 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (31/32:ℚ) pw390.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw390 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111011 : CornerCheck form profiles criticalQ box_1111111111011 :=
  cornerCheck_leaf box_1111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt97 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_split box_111111111101 true check_1111111111010 check_1111111111011

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def box_11111111111000 : RayRectangle := box_1111111111100.half false false

private def pw391 := cornerPower qLo qHi (62937/64000:ℚ) (9738029452433,9738029452438) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (63063/64000:ℚ) (9768947263446,9768947263451) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (62063/64000:ℚ) (9524565521514,9524565521520) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (60063/64000:ℚ) (9042695408918,9042695408927) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw379,pw277,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (12673/12800:ℚ) (9843198987306,9843198987310) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (12727/12800:ℚ) (9909758506261,9909758506264) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (12327/12800:ℚ) (9420669846938,9420669846944) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (12127/12800:ℚ) (9179566685905,9179566685913) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw379,pw342,![pw395,pw396,pw397,pw398]⟩

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_leaf box_11111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt92 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def pw399 := cornerPower qLo qHi (31717/32000:ℚ) (9860192892224,9860192892228) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (31783/32000:ℚ) (9892733106020,9892733106024) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (31283/32000:ℚ) (9647203927847,9647203927853) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (30783/32000:ℚ) (9403959701912,9403959701918) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw277,pw342,![pw399,pw400,pw401,pw402]⟩

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_leaf box_11111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt97 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def box_11111111111010 : RayRectangle := box_1111111111101.half false false

private def box_111111111110100 : RayRectangle := box_11111111111010.half true false

private def pw403 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (6351/6400:ℚ) (9878923334433,9878923334437) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (6399/6400:ℚ) (9997523609270,9997523609273) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (6049/6400:ℚ) (9144798516213,9144798516222) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (5999/6400:ℚ) (9025282220560,9025282220569) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw212,pw403,![pw404,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (63579/64000:ℚ) (9895939964014,9895939964018) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (63921/64000:ℚ) (9980442683696,9980442683699) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (61421/64000:ℚ) (9368879874307,9368879874315) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (60921/64000:ℚ) (9248286528595,9248286528603) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw379,pw403,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap38Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (127/128:ℚ) pw355.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw355 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110100 : CornerCheck form profiles criticalQ box_111111111110100 :=
  cornerCheck_leaf box_111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt104 pt102 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111110101 : RayRectangle := box_11111111111010.half true true

private def pw413 := cornerPower qLo qHi (63793/64000:ℚ) (9948784885930,9948784885933) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (64207/64000:ℚ) (10051312104295,10051312104299) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (61207/64000:ℚ) (9317195347342,9317195347349) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw379,pw0,![pw413,pw414,pw415,pw415]⟩

private def pw416 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1:ℚ) pw416.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw416 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110101 : CornerCheck form profiles criticalQ box_111111111110101 :=
  cornerCheck_leaf box_111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt95 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11111111111010 : CornerCheck form profiles criticalQ box_11111111111010 :=
  cornerCheck_split box_11111111111010 true check_111111111110100 check_111111111110101

private def box_11111111111011 : RayRectangle := box_1111111111101.half false true

private def box_111111111110110 : RayRectangle := box_11111111111011.half true false

private def pw417 := cornerPower qLo qHi (1989/2000:ℚ) (9912967399842,9912967399846) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (15963/16000:ℚ) (9963372540334,9963372540337) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (3897/4000:ℚ) (9594956977945,9594956977951) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (15463/16000:ℚ) (9473293364520,9473293364527) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw277,pw403,![pw417,pw418,pw419,pw420]⟩

private theorem check_111111111110110 : CornerCheck form profiles criticalQ box_111111111110110 :=
  cornerCheck_leaf box_111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt105 pt103 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111110111 : RayRectangle := box_11111111111011.half true true

private def box_1111111111101110 : RayRectangle := box_111111111110111.half false false

private def pw421 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (127227/128000:ℚ) (9904452331452,9904452331455) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (127773/128000:ℚ) (9971906263936,9971906263939) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (123773/128000:ℚ) (9481669740562,9481669740568) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (122773/128000:ℚ) (9360540422288,9360540422295) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw421,pw403,![pw422,pw423,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (25531/25600:ℚ) (9957313997311,9957313997315) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (25669/25600:ℚ) (10042753357000,10042753357003) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (24669/25600:ℚ) (9429756039006,9429756039013) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw421,pw0,![pw426,pw427,pw428,pw428]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (123/128:ℚ) pw390.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw390 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111101110 : CornerCheck form profiles criticalQ box_1111111111101110 :=
  cornerCheck_leaf box_1111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt106 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111101111 : RayRectangle := box_111111111110111.half false true

private def pw429 := cornerPower qLo qHi (31931/32000:ℚ) (9965845805884,9965845805887) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (32069/32000:ℚ) (10034197300869,10034197300872) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (31069/32000:ℚ) (9542814817375,9542814817381) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw277,pw0,![pw429,pw430,pw431,pw431]⟩

private def pw432 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (123/128:ℚ) (31/32:ℚ) pw432.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw432 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111101111 : CornerCheck form profiles criticalQ box_1111111111101111 :=
  cornerCheck_leaf box_1111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt107 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_111111111110111 : CornerCheck form profiles criticalQ box_111111111110111 :=
  cornerCheck_split box_111111111110111 false check_1111111111101110 check_1111111111101111

private theorem check_11111111111011 : CornerCheck form profiles criticalQ box_11111111111011 :=
  cornerCheck_split box_11111111111011 true check_111111111110110 check_111111111110111

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_split box_1111111111101 false check_11111111111010 check_11111111111011

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def pw433 := cornerPower qLo qHi (2523/2560:ℚ) (9771893703062,9771893703067) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (2517/2560:ℚ) (9735086785811,9735086785815) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (2557/2560:ℚ) (9981432587916,9981432587919) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (2477/2560:ℚ) (9491020516083,9491020516090) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw342,pw277,![pw433,pw434,pw435,pw436]⟩

private def pw437 := cornerPower qLo qHi (63503/64000:ℚ) (9877197613635,9877197613639) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (63497/64000:ℚ) (9875718512943,9875718512947) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (62497/64000:ℚ) (9630346511181,9630346511186) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw342,pw342,![pw437,pw438,pw438,pw439]⟩

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_leaf box_11111111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt103 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def box_111111111111010 : RayRectangle := box_11111111111101.half true false

private def pw440 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (63289/64000:ℚ) (9824493587037,9824493587041) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (63211/64000:ℚ) (9805309597420,9805309597424) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (63711/64000:ℚ) (9928523622544,9928523622548) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (62211/64000:ℚ) (9560589843774,9560589843780) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw342,pw440,![pw441,pw442,pw443,pw444]⟩

private def pw445 := cornerPower qLo qHi (31679/32000:ℚ) (9841475572482,9841475572486) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (31571/32000:ℚ) (9788350683607,9788350683612) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (32321/32000:ℚ) (10159457379439,10159457379443) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw440,![pw445,pw446,pw447,pw446]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (125/128:ℚ) pw290.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111010 : CornerCheck form profiles criticalQ box_111111111111010 :=
  cornerCheck_leaf box_111111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt113 pt100 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111111111011 : RayRectangle := box_11111111111101.half true true

private def pw448 := cornerPower qLo qHi (15893/16000:ℚ) (9894213146658,9894213146662) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (15857/16000:ℚ) (9858714731904,9858714731908) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (16107/16000:ℚ) (10106201497503,10106201497507) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw342,![pw448,pw449,pw450,pw449]⟩

private def pw451 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (63/64:ℚ) pw451.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw451 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111011 : CornerCheck form profiles criticalQ box_111111111111011 :=
  cornerCheck_leaf box_111111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt112 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_split box_11111111111101 true check_111111111111010 check_111111111111011

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def box_111111111111100 : RayRectangle := box_11111111111110.half true false

private def box_1111111111111000 : RayRectangle := box_111111111111100.half false false

private def pw452 := cornerPower qLo qHi (126937/128000:ℚ) (9868693901173,9868693901177) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (127063/128000:ℚ) (9884224458282,9884224458286) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (126063/128000:ℚ) (9761214419847,9761214419852) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (124063/128000:ℚ) (9516904662415,9516904662421) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw440,pw342,![pw452,pw453,pw454,pw455]⟩

private def pw456 := cornerPower qLo qHi (25473/25600:ℚ) (9921485168579,9921485168582) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (25527/25600:ℚ) (9954841513493,9954841513497) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (25127/25600:ℚ) (9708740041935,9708740041940) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (24927/25600:ℚ) (9586543793006,9586543793011) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw440,pw403,![pw456,pw457,pw458,pw459]⟩

private theorem check_1111111111111000 : CornerCheck form profiles criticalQ box_1111111111111000 :=
  cornerCheck_leaf box_1111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt107 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111111111001 : RayRectangle := box_111111111111100.half false true

private def pw460 := cornerPower qLo qHi (63717/64000:ℚ) (9930005637054,9930005637057) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (63783/64000:ℚ) (9946313184020,9946313184023) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (63283/64000:ℚ) (9823017404242,9823017404246) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (62783/64000:ℚ) (9700290162008,9700290162013) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw342,pw403,![pw460,pw461,pw462,pw463]⟩

private theorem check_1111111111111001 : CornerCheck form profiles criticalQ box_1111111111111001 :=
  cornerCheck_leaf box_1111111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt112 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_111111111111100 : CornerCheck form profiles criticalQ box_111111111111100 :=
  cornerCheck_split box_111111111111100 false check_1111111111111000 check_1111111111111001

private def box_111111111111101 : RayRectangle := box_11111111111110.half true true

private def box_1111111111111010 : RayRectangle := box_111111111111101.half false false

private def box_11111111111110100 : RayRectangle := box_1111111111111010.half true false

private def pw464 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (12751/12800:ℚ) (9939393624617,9939393624620) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (12799/12800:ℚ) (9998761776339,9998761776342) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (12449/12800:ℚ) (9568872789658,9568872789664) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (12399/12800:ℚ) (9508030639673,9508030639679) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw277,pw464,![pw465,pw466,pw467,pw468]⟩

private def pw469 := cornerPower qLo qHi (127579/128000:ℚ) (9947919764478,9947919764482) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (127921/128000:ℚ) (9990219575555,9990219575558) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (125421/128000:ℚ) (9682542018620,9682542018625) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (124921/128000:ℚ) (9621433583108,9621433583113) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw440,pw464,![pw469,pw470,pw471,pw472]⟩

private def pw473 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap44Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (255/256:ℚ) pw416.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw416 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110100 : CornerCheck form profiles criticalQ box_11111111111110100 :=
  cornerCheck_leaf box_11111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt119 pt117 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111111110101 : RayRectangle := box_1111111111111010.half true true

private def pw474 := cornerPower qLo qHi (127793/128000:ℚ) (9974380311044,9974380311047) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (128207/128000:ℚ) (10025643936501,10025643936504) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (125207/128000:ℚ) (9656370130365,9656370130370) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw440,pw0,![pw474,pw475,pw476,pw476]⟩

private def pw477 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (255/256:ℚ) (1:ℚ) pw477.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw477 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110101 : CornerCheck form profiles criticalQ box_11111111111110101 :=
  cornerCheck_leaf box_11111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt110 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1111111111111010 : CornerCheck form profiles criticalQ box_1111111111111010 :=
  cornerCheck_split box_1111111111111010 true check_11111111111110100 check_11111111111110101

private def box_1111111111111011 : RayRectangle := box_111111111111101.half false true

private def box_11111111111110110 : RayRectangle := box_1111111111111011.half true false

private def pw478 := cornerPower qLo qHi (3989/4000:ℚ) (9956448602198,9956448602201) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (31963/32000:ℚ) (9981680069632,9981680069636) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (7897/8000:ℚ) (9796705895771,9796705895775) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (31463/32000:ℚ) (9735331995492,9735331995497) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw342,pw464,![pw478,pw479,pw480,pw481]⟩

private theorem check_11111111111110110 : CornerCheck form profiles criticalQ box_11111111111110110 :=
  cornerCheck_leaf box_11111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt120 pt118 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111111110111 : RayRectangle := box_1111111111111011.half true true

private def box_111111111111101110 : RayRectangle := box_11111111111110111.half false false

private def pw482 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (255227/256000:ℚ) (9952183846144,9952183846147) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (255773/256000:ℚ) (9985949485698,9985949485701) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (251773/256000:ℚ) (9739562221293,9739562221298) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (250773/256000:ℚ) (9678320951341,9678320951346) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw482,pw464,![pw483,pw484,pw485,pw486]⟩

private def pw487 := cornerPower qLo qHi (51131/51200:ℚ) (9978648574654,9978648574657) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (51269/51200:ℚ) (10021368263917,10021368263920) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (50269/51200:ℚ) (9713333506801,9713333506806) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw482,pw0,![pw487,pw488,pw489,pw489]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (251/256:ℚ) pw451.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw451 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111101110 : CornerCheck form profiles criticalQ box_111111111111101110 :=
  cornerCheck_leaf box_111111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt121 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_111111111111101111 : RayRectangle := box_11111111111110111.half false true

private def pw490 := cornerPower qLo qHi (63931/64000:ℚ) (9982917512185,9982917512188) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (64069/64000:ℚ) (10017093264499,10017093264502) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (63069/64000:ℚ) (9770420442262,9770420442267) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw342,pw0,![pw490,pw491,pw492,pw492]⟩

private def pw493 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (251/256:ℚ) (63/64:ℚ) pw493.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw493 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111101111 : CornerCheck form profiles criticalQ box_111111111111101111 :=
  cornerCheck_leaf box_111111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt124 pt122 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11111111111110111 : CornerCheck form profiles criticalQ box_11111111111110111 :=
  cornerCheck_split box_11111111111110111 false check_111111111111101110 check_111111111111101111

private theorem check_1111111111111011 : CornerCheck form profiles criticalQ box_1111111111111011 :=
  cornerCheck_split box_1111111111111011 true check_11111111111110110 check_11111111111110111

private theorem check_111111111111101 : CornerCheck form profiles criticalQ box_111111111111101 :=
  cornerCheck_split box_111111111111101 false check_1111111111111010 check_1111111111111011

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_split box_11111111111110 true check_111111111111100 check_111111111111101

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def pw494 := cornerPower qLo qHi (5083/5120:ℚ) (9885704029000,9885704029003) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (5077/5120:ℚ) (9867215270614,9867215270618) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (5117/5120:ℚ) (9990714702022,9990714702025) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (5037/5120:ℚ) (9744283708775,9744283708779) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw403,pw342,![pw494,pw495,pw496,pw497]⟩

private def pw498 := cornerPower qLo qHi (127503/128000:ℚ) (9938528804661,9938528804664) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (127497/128000:ℚ) (9937787552518,9937787552521) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (126497/128000:ℚ) (9814530942044,9814530942048) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw403,pw403,![pw498,pw499,pw499,pw500]⟩

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_leaf box_1111111111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt118 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def box_11111111111111010 : RayRectangle := box_1111111111111101.half true false

private def pw501 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (127289/128000:ℚ) (9912103429236,9912103429240) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (127211/128000:ℚ) (9902478208586,9902478208590) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (127711/128000:ℚ) (9964238157505,9964238157508) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (126211/128000:ℚ) (9779384046304,9779384046309) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw403,pw501,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (63679/64000:ℚ) (9920620924052,9920620924056) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (63571/64000:ℚ) (9893966467544,9893966467548) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (64321/64000:ℚ) (10079612313064,10079612313067) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw0,pw501,![pw506,pw507,pw508,pw507]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (253/256:ℚ) pw355.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw355 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111010 : CornerCheck form profiles criticalQ box_11111111111111010 :=
  cornerCheck_leaf box_11111111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt128 pt115 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11111111111111011 : RayRectangle := box_1111111111111101.half true true

private def pw509 := cornerPower qLo qHi (31893/32000:ℚ) (9947054670793,9947054670796) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (31857/32000:ℚ) (9929264619594,9929264619598) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (32107/32000:ℚ) (10053048990075,10053048990078) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw0,pw403,![pw509,pw510,pw511,pw510]⟩

private def pw512 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (253/256:ℚ) (127/128:ℚ) pw512.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw512 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111011 : CornerCheck form profiles criticalQ box_11111111111111011 :=
  cornerCheck_leaf box_11111111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt127 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_split box_1111111111111101 true check_11111111111111010 check_11111111111111011

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def box_11111111111111100 : RayRectangle := box_1111111111111110.half true false

private def box_111111111111111000 : RayRectangle := box_11111111111111100.half false false

private def pw513 := cornerPower qLo qHi (254937/256000:ℚ) (9934266883504,9934266883507) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (255063/256000:ℚ) (9942050030984,9942050030988) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (254063/256000:ℚ) (9880340974041,9880340974044) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (252063/256000:ℚ) (9757348845612,9757348845617) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw501,pw403,![pw513,pw514,pw515,pw516]⟩

private def pw517 := cornerPower qLo qHi (51073/51200:ℚ) (9960714032565,9960714032568) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (51127/51200:ℚ) (9977411327433,9977411327436) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (50727/51200:ℚ) (9853972853053,9853972853057) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (50527/51200:ℚ) (9792466525495,9792466525500) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw501,pw464,![pw517,pw518,pw519,pw520]⟩

private theorem check_111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111000 :=
  cornerCheck_leaf box_111111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt122 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111111111111001 : RayRectangle := box_11111111111111100.half false true

private def pw521 := cornerPower qLo qHi (127717/128000:ℚ) (9964980137170,9964980137173) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (127783/128000:ℚ) (9973143259176,9973143259179) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (127283/128000:ℚ) (9911362905123,9911362905126) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (126783/128000:ℚ) (9849724352277,9849724352281) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw403,pw464,![pw521,pw522,pw523,pw524]⟩

private theorem check_111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111001 :=
  cornerCheck_leaf box_111111111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt127 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_11111111111111100 : CornerCheck form profiles criticalQ box_11111111111111100 :=
  cornerCheck_split box_11111111111111100 false check_111111111111111000 check_111111111111111001

private def box_11111111111111101 : RayRectangle := box_1111111111111110.half true true

private def box_111111111111111010 : RayRectangle := box_11111111111111101.half false false

private def box_1111111111111110100 : RayRectangle := box_111111111111111010.half true false

private def pw525 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (25551/25600:ℚ) (9969679815214,9969679815217) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (25599/25600:ℚ) (9999380881095,9999380881098) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (25249/25600:ℚ) (9783559911001,9783559911006) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (25199/25600:ℚ) (9752870394963,9752870394968) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw342,pw525,![pw526,pw527,pw528,pw529]⟩

private def pw530 := cornerPower qLo qHi (255579/256000:ℚ) (9973947336448,9973947336452) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (255921/256000:ℚ) (9995109346260,9995109346263) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (253421/256000:ℚ) (9840798547130,9840798547135) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (252921/256000:ℚ) (9810042821387,9810042821391) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw501,pw525,![pw530,pw531,pw532,pw533]⟩

private def pw534 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap50Cap : ℚ := cornerSeparatedError qHi (255/256:ℚ) (511/512:ℚ) pw477.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw477 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110100 : CornerCheck form profiles criticalQ box_1111111111111110100 :=
  cornerCheck_leaf box_1111111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt134 pt132 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_1111111111111110101 : RayRectangle := box_111111111111111010.half true true

private def pw535 := cornerPower qLo qHi (255793/256000:ℚ) (9987187123560,9987187123563) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (256207/256000:ℚ) (10012818938323,10012818938326) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (253207/256000:ℚ) (9827630747292,9827630747297) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw501,pw0,![pw535,pw536,pw537,pw537]⟩

private def pw538 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (511/512:ℚ) (1:ℚ) pw538.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw538 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110101 : CornerCheck form profiles criticalQ box_1111111111111110101 :=
  cornerCheck_leaf box_1111111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt125 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_111111111111111010 : CornerCheck form profiles criticalQ box_111111111111111010 :=
  cornerCheck_split box_111111111111111010 true check_1111111111111110100 check_1111111111111110101

private def box_111111111111111011 : RayRectangle := box_11111111111111101.half false true

private def box_1111111111111110110 : RayRectangle := box_111111111111111011.half true false

private def pw539 := cornerPower qLo qHi (7989/8000:ℚ) (9978215531686,9978215531689) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (63963/64000:ℚ) (9990838485054,9990838485057) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (15897/16000:ℚ) (9898160321178,9898160321182) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (63463/64000:ℚ) (9867338486704,9867338486708) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw403,pw525,![pw539,pw540,pw541,pw542]⟩

private theorem check_1111111111111110110 : CornerCheck form profiles criticalQ box_1111111111111110110 :=
  cornerCheck_leaf box_1111111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt135 pt133 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_1111111111111110111 : RayRectangle := box_111111111111111011.half true true

private def box_11111111111111101110 : RayRectangle := box_1111111111111110111.half false false

private def pw543 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (511227/512000:ℚ) (9976081349822,9976081349825) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (511773/512000:ℚ) (9992973831449,9992973831452) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (507773/512000:ℚ) (9869464053641,9869464053645) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (506773/512000:ℚ) (9838675260944,9838675260948) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw543,pw525,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (102331/102400:ℚ) (9989322181916,9989322181919) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (102469/102400:ℚ) (10010682027724,10010682027727) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (101469/102400:ℚ) (9856282104462,9856282104465) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw543,pw0,![pw548,pw549,pw550,pw550]⟩

private def gap52Cap : ℚ := cornerSeparatedError qHi (253/256:ℚ) (507/512:ℚ) pw512.cert.values.hi

private theorem gap52 : MomentGapBound criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentGapBound_rational_separated pw512 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111101110 : CornerCheck form profiles criticalQ box_11111111111111101110 :=
  cornerCheck_leaf box_11111111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt136 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private def box_11111111111111101111 : RayRectangle := box_1111111111111110111.half false true

private def pw551 := cornerPower qLo qHi (127931/128000:ℚ) (9991457408704,9991457408707) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (128069/128000:ℚ) (10008545285464,10008545285467) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (127069/128000:ℚ) (9884964233424,9884964233428) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw403,pw0,![pw551,pw552,pw553,pw553]⟩

private def pw554 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap53Cap : ℚ := cornerSeparatedError qHi (507/512:ℚ) (127/128:ℚ) pw554.cert.values.hi

private theorem gap53 : MomentGapBound criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentGapBound_rational_separated pw554 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111101111 : CornerCheck form profiles criticalQ box_11111111111111101111 :=
  cornerCheck_leaf box_11111111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt137 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_1111111111111110111 : CornerCheck form profiles criticalQ box_1111111111111110111 :=
  cornerCheck_split box_1111111111111110111 false check_11111111111111101110 check_11111111111111101111

private theorem check_111111111111111011 : CornerCheck form profiles criticalQ box_111111111111111011 :=
  cornerCheck_split box_111111111111111011 true check_1111111111111110110 check_1111111111111110111

private theorem check_11111111111111101 : CornerCheck form profiles criticalQ box_11111111111111101 :=
  cornerCheck_split box_11111111111111101 false check_111111111111111010 check_111111111111111011

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_split box_1111111111111110 true check_11111111111111100 check_11111111111111101

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 false check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 true check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 false check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 true check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 false check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 true check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)], ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)], ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfDirectBox11Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)], ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)], ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaHalfDirectBox11Chart2.center x y,?_⟩
  intro j
  have H := HlawkaHalfDirectBox11Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

