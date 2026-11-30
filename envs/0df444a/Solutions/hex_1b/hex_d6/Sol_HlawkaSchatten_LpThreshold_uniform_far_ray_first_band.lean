-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.uniform_far_ray_first_band
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T08:50:42.601061+00:00
-- url     : https://prove2.me/submissions/f1dc37e4-2ee4-4d68-941a-a80165838abf

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false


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
private def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

def uniformRadius : ℚ := 13/200
def uniformAxisGain : ℚ := 67/50
def uniformTailSplit : ℚ := 7/25

structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2

def farRectRoot : RayRectangle := ⟨⟨0,1⟩,⟨0,1⟩⟩
def farExponent : RatInterval := ⟨39624/25000,396241/250000⟩

def farInputs (r : RayRectangle) : Fin (2+4) → RatInterval :=
  let A := RatInterval.point 1
  let B := RatInterval.point (-1)
  let x := r.horizontal
  let y := r.vertical
  Fin.addCases ![x,y]
    ![((A.add x).add y).absolute,((A.sub x).sub y).absolute,
      ((B.add x).sub y).absolute,((B.sub x).add y).absolute]

noncomputable def farValues (x y : ℝ) : Fin (2+4) → ℝ :=
  Fin.addCases ![x,y] ![|1+x+y|,|1-x-y|,|-1+x-y|,|-1-x+y|]

theorem farInputs_sound {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (i : Fin (2+4)) :
    (farInputs r i).Contains (farValues x y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · exact hx
    · exact hy
  · have hp : (RatInterval.point 1).Contains (1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    have hn : (RatInterval.point (-1)).Contains (-1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    fin_cases j
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_add hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_sub hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_add hn hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_sub hn hx) hy)

def farMomentsBound (data : Fin (2+4) → PowerRangeWitness) (i : Fin 4) : RatInterval :=
  ((data (Fin.natAdd 2 i)).result).scale (1/3)

noncomputable def farMoments (q x y : ℝ) (i : Fin 4) : ℝ :=
  (farValues x y (Fin.natAdd 2 i))^q/3

def farSlackBound (data : Fin (2+4) → PowerRangeWitness) : RatInterval :=
  (((((RatInterval.point 1).add (data 0).result).add (data 1).result).scale (1/3)).sub
    ((RatInterval.sum (farMomentsBound data)).scale (1/4))).sub
    (RatInterval.point (uniformAxisGain*uniformRadius^2))

noncomputable def farSlack (q x y : ℝ) : ℝ :=
  (1+x^q+y^q)/3-(∑ i,farMoments q x y i)/4-
      ((uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2)

def allPairs {R : Type*} [Add R] (f : Fin 4 → Fin 4 → R) : R :=
  f 0 1+f 0 2+f 0 3+f 1 2+f 1 3+f 2 3

def farVarianceUpper (data : Fin (2+4) → PowerRangeWitness) : ℚ :=
  (allPairs fun i j => ((farMomentsBound data i).sub (farMomentsBound data j)).absUpper^2)/4

noncomputable def farVariance (q x y : ℝ) : ℝ :=
  (allPairs fun i j => (farMoments q x y i-farMoments q x y j)^2)/4

def FarRectValid (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Prop :=
  (∀ i,(data i).Valid (farInputs r i) farExponent) ∧
    0≤(farSlackBound data).lo ∧
    uniformRadius^2*farVarianceUpper data≤(farSlackBound data).lo^2

instance (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Decidable (FarRectValid r data) := by
  unfold FarRectValid
  infer_instance

theorem farRect_sound {r : RayRectangle} {data : Fin (2+4) → PowerRangeWitness} {x y : ℝ}
    (H : FarRectValid r data) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have hpow (i : Fin (2+4)) : (data i).result.Contains ((farValues x y i)^criticalQ) :=
    PowerRangeWitness.sound (H.1 i) (by norm_num [farExponent]) (farInputs_sound hx hy i)
      criticalQ_rational_bounds
  have hM (i : Fin 4) : (farMomentsBound data i).Contains (farMoments criticalQ x y i) := by
    have hm := RatInterval.contains_scale (hpow (Fin.natAdd 2 i)) (1/3)
    convert hm using 1 <;> first | rfl | simp only [farMoments,one_div,Rat.cast_div,Rat.cast_one] <;> ring
  have hh (i j : Fin 4) :
      (farMoments criticalQ x y i-farMoments criticalQ x y j)^2≤
        (((farMomentsBound data i).sub (farMomentsBound data j)).absUpper:ℝ)^2 := by
    have H := RatInterval.abs_le_upper (RatInterval.contains_sub (hM i) (hM j))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have hv : farVariance criticalQ x y≤(farVarianceUpper data:ℝ) := by
    unfold farVariance farVarianceUpper
    simp only [allPairs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_pow]
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (hh 0 1) (hh 0 2)) (hh 0 3)) (hh 1 2)) (hh 1 3)) (hh 2 3)) (by norm_num)
  have hxP : (data 0).result.Contains (x^criticalQ) := hpow 0
  have hyP : (data 1).result.Contains (y^criticalQ) := hpow 1
  have hS := RatInterval.contains_sub
    (RatInterval.contains_sub (RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (RatInterval.point_contains 1) hxP) hyP) (1/3))
      (RatInterval.contains_scale (RatInterval.contains_sum hM) (1/4)))
    (RatInterval.point_contains (uniformAxisGain*uniformRadius^2))
  have hBound : (farSlackBound data).Contains (farSlack criticalQ x y) := by
    convert hS using 1 <;> first | rfl |
      simp only [farSlack,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> ring
  have hs : (0:ℝ)≤(farSlackBound data).lo := by exact_mod_cast H.2.1
  have hv' : (uniformRadius:ℝ)^2*(farVarianceUpper data:ℝ)≤((farSlackBound data).lo:ℝ)^2 := by
    exact_mod_cast H.2.2
  exact ⟨hs.trans hBound.1,(mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (hv'.trans (pow_le_pow_left₀ hs hBound.1 2))⟩

inductive UniformFarTree where
  | excluded
  | leaf (data : Fin (2+4) → PowerRangeWitness)
  | split (axis : Bool) (first last : UniformFarTree)

def UniformFarTree.Valid (r : RayRectangle) : UniformFarTree → Prop
  | .excluded => r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit
  | .leaf data => FarRectValid r data
  | .split axis first last => first.Valid (r.half axis false) ∧ last.Valid (r.half axis true)

instance UniformFarTree.validDecidable (r : RayRectangle) (tree : UniformFarTree) :
    Decidable (tree.Valid r) :=
  match tree with
  | .excluded => inferInstanceAs
      (Decidable (r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit))
  | .leaf data => inferInstanceAs (Decidable (FarRectValid r data))
  | .split axis first last =>
    @instDecidableAnd _ _ (UniformFarTree.validDecidable (r.half axis false) first)
      (UniformFarTree.validDecidable (r.half axis true) last)

theorem UniformFarTree.sound {tree : UniformFarTree} {r : RayRectangle} {x y : ℝ}
    (H : tree.Valid r) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  induction tree generalizing r with
  | excluded =>
    have h : r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit := H
    rcases h with h | h
    · have J : (r.horizontal.hi:ℝ)<r.vertical.lo := by exact_mod_cast h
      exact False.elim ((hx.2.trans_lt J).not_ge (hy.1.trans hOrder))
    · have J : (r.horizontal.hi:ℝ)+(r.vertical.hi:ℝ)<uniformTailSplit := by exact_mod_cast h
      exact False.elim (((add_le_add hx.2 hy.2).trans_lt J).not_ge hTail)
  | leaf data => exact farRect_sound H hx hy
  | split axis first last left right =>
    obtain ⟨side,Hx,Hy⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 Hx Hy
    · exact right H.2 Hx Hy


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 18000000

private structure FarPower where
  base : ℚ
  cert : PowerIntervalCertificate
  checked : cert.Valid base farExponent.lo farExponent.hi

private abbrev farRanges (p : Fin (2+4) → FarPower × FarPower)
    (i : Fin (2+4)) : PowerRangeWitness :=
  ⟨(p i).1.cert,(p i).2.cert⟩

private theorem farRanges_valid (r : RayRectangle) (p : Fin (2+4) → FarPower × FarPower)
    (hb : ∀ i, (farInputs r i).lo=(p i).1.base ∧
      (farInputs r i).hi=(p i).2.base ∧ 0≤(farInputs r i).lo)
    (hs : 0≤(farSlackBound (farRanges p)).lo ∧
      uniformRadius^2*farVarianceUpper (farRanges p)≤(farSlackBound (farRanges p)).lo^2) :
    (UniformFarTree.leaf (farRanges p)).Valid r := by
  refine ⟨fun i => ?_,hs⟩
  obtain ⟨hl,hh,hpos⟩ := hb i
  change 0≤(farInputs r i).lo ∧
    (p i).1.cert.Valid (farInputs r i).lo farExponent.lo farExponent.hi ∧
    (p i).2.cert.Valid (farInputs r i).hi farExponent.lo farExponent.hi
  exact ⟨hpos,hl.symm ▸ (p i).1.checked,hh.symm ▸ (p i).2.checked⟩

private def rect_000 : RayRectangle := ((((farRectRoot).half false false).half true false).half false false)

private def rect_0000 : RayRectangle := (rect_000.half true false)

private def rect_00000 : RayRectangle := (rect_0000.half false false)

private def rect_000000 : RayRectangle := (rect_00000.half true false)

private def far_node_000000 : UniformFarTree := .excluded

private theorem far_node_000000_valid : far_node_000000.Valid rect_000000 := by decide +kernel

private def rect_000001 : RayRectangle := (rect_00000.half true true)

private def rect_0000010 : RayRectangle := (rect_000001.half false false)

private def far_node_0000010 : UniformFarTree := .excluded

private theorem far_node_0000010_valid : far_node_0000010.Valid rect_0000010 := by decide +kernel

private def rect_0000011 : RayRectangle := (rect_000001.half false true)

private def rect_00000110 : RayRectangle := (rect_0000011.half true false)

private def rect_000001100 : RayRectangle := (rect_00000110.half false false)

private def far_node_000001100 : UniformFarTree := .excluded

private theorem far_node_000001100_valid : far_node_000001100.Valid rect_000001100 := by decide +kernel

private def rect_000001101 : RayRectangle := (rect_00000110.half false true)

private def rect_0000011010 : RayRectangle := (rect_000001101.half true false)

private def rect_00000110100 : RayRectangle := (rect_0000011010.half false false)

private def far_node_00000110100 : UniformFarTree := .excluded

private theorem far_node_00000110100_valid : far_node_00000110100.Valid rect_00000110100 := by decide +kernel

private def rect_00000110101 : RayRectangle := (rect_0000011010.half false true)

private def rect_000001101010 : RayRectangle := (rect_00000110101.half true false)

private def far_node_000001101010 : UniformFarTree := .excluded

private theorem far_node_000001101010_valid : far_node_000001101010.Valid rect_000001101010 := by decide +kernel

private def rect_000001101011 : RayRectangle := (rect_00000110101.half true true)

private def far_node_000001101011 : UniformFarTree := .excluded

private theorem far_node_000001101011_valid : far_node_000001101011.Valid rect_000001101011 := by decide +kernel

private def far_node_00000110101 : UniformFarTree := .split true far_node_000001101010 far_node_000001101011

private theorem far_node_00000110101_valid : far_node_00000110101.Valid rect_00000110101 := ⟨far_node_000001101010_valid, far_node_000001101011_valid⟩

private def far_node_0000011010 : UniformFarTree := .split false far_node_00000110100 far_node_00000110101

private theorem far_node_0000011010_valid : far_node_0000011010.Valid rect_0000011010 := ⟨far_node_00000110100_valid, far_node_00000110101_valid⟩

private def rect_0000011011 : RayRectangle := (rect_000001101.half true true)

private def far_node_0000011011 : UniformFarTree := .excluded

private theorem far_node_0000011011_valid : far_node_0000011011.Valid rect_0000011011 := by decide +kernel

private def far_node_000001101 : UniformFarTree := .split true far_node_0000011010 far_node_0000011011

private theorem far_node_000001101_valid : far_node_000001101.Valid rect_000001101 := ⟨far_node_0000011010_valid, far_node_0000011011_valid⟩

private def far_node_00000110 : UniformFarTree := .split false far_node_000001100 far_node_000001101

private theorem far_node_00000110_valid : far_node_00000110.Valid rect_00000110 := ⟨far_node_000001100_valid, far_node_000001101_valid⟩

private def rect_00000111 : RayRectangle := (rect_0000011.half true true)

private def far_node_00000111 : UniformFarTree := .excluded

private theorem far_node_00000111_valid : far_node_00000111.Valid rect_00000111 := by decide +kernel

private def far_node_0000011 : UniformFarTree := .split true far_node_00000110 far_node_00000111

private theorem far_node_0000011_valid : far_node_0000011.Valid rect_0000011 := ⟨far_node_00000110_valid, far_node_00000111_valid⟩

private def far_node_000001 : UniformFarTree := .split false far_node_0000010 far_node_0000011

private theorem far_node_000001_valid : far_node_000001.Valid rect_000001 := ⟨far_node_0000010_valid, far_node_0000011_valid⟩

private def far_node_00000 : UniformFarTree := .split true far_node_000000 far_node_000001

private theorem far_node_00000_valid : far_node_00000.Valid rect_00000 := ⟨far_node_000000_valid, far_node_000001_valid⟩

private def rect_00001 : RayRectangle := (rect_0000.half false true)

private def rect_000010 : RayRectangle := (rect_00001.half true false)

private def rect_0000100 : RayRectangle := (rect_000010.half false false)

private def rect_00001000 : RayRectangle := (rect_0000100.half true false)

private def far_node_00001000 : UniformFarTree := .excluded

private theorem far_node_00001000_valid : far_node_00001000.Valid rect_00001000 := by decide +kernel

private def rect_00001001 : RayRectangle := (rect_0000100.half true true)

private def rect_000010010 : RayRectangle := (rect_00001001.half false false)

private def rect_0000100100 : RayRectangle := (rect_000010010.half true false)

private def far_node_0000100100 : UniformFarTree := .excluded

private theorem far_node_0000100100_valid : far_node_0000100100.Valid rect_0000100100 := by decide +kernel

private def rect_0000100101 : RayRectangle := (rect_000010010.half true true)

private def rect_00001001010 : RayRectangle := (rect_0000100101.half false false)

private def far_node_00001001010 : UniformFarTree := .excluded

private theorem far_node_00001001010_valid : far_node_00001001010.Valid rect_00001001010 := by decide +kernel

private def rect_00001001011 : RayRectangle := (rect_0000100101.half false true)

private def rect_000010010110 : RayRectangle := (rect_00001001011.half true false)

private def far_node_000010010110 : UniformFarTree := .excluded

private theorem far_node_000010010110_valid : far_node_000010010110.Valid rect_000010010110 := by decide +kernel

private def rect_000010010111 : RayRectangle := (rect_00001001011.half true true)

private def rect_0000100101110 : RayRectangle := (rect_000010010111.half false false)

private def far_node_0000100101110 : UniformFarTree := .excluded

private theorem far_node_0000100101110_valid : far_node_0000100101110.Valid rect_0000100101110 := by decide +kernel

private def rect_0000100101111 : RayRectangle := (rect_000010010111.half false true)

private def rect_00001001011110 : RayRectangle := (rect_0000100101111.half true false)

private def far_node_00001001011110 : UniformFarTree := .excluded

private theorem far_node_00001001011110_valid : far_node_00001001011110.Valid rect_00001001011110 := by decide +kernel

private def rect_00001001011111 : RayRectangle := (rect_0000100101111.half true true)

private def rect_000010010111110 : RayRectangle := (rect_00001001011111.half false false)

private def far_node_000010010111110 : UniformFarTree := .excluded

private theorem far_node_000010010111110_valid : far_node_000010010111110.Valid rect_000010010111110 := by decide +kernel

private def rect_000010010111111 : RayRectangle := (rect_00001001011111.half false true)

private def rect_0000100101111110 : RayRectangle := (rect_000010010111111.half true false)

private def far_node_0000100101111110 : UniformFarTree := .excluded

private theorem far_node_0000100101111110_valid : far_node_0000100101111110.Valid rect_0000100101111110 := by decide +kernel

private def rect_0000100101111111 : RayRectangle := (rect_000010010111111.half true true)

private def power_0 : FarPower := ⟨(39/256:ℚ), ⟨⟨(5067648401/100000000000:ℚ), (63346081783/1250000000000:ℚ)⟩, ⟨39, 32, -3⟩, ⟨5067648401, 3125000000, -5⟩, ⟨63346081783, 39062500000, -5⟩⟩, by decide +kernel⟩

private def power_1 : FarPower := ⟨(5/32:ℚ), ⟨⟨(527513725001/10000000000000:ℚ), (527517641909/10000000000000:ℚ)⟩, ⟨5, 4, -3⟩, ⟨527513725001, 312500000000, -5⟩, ⟨527517641909, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_2 : FarPower := ⟨(31/256:ℚ), ⟨⟨(352193184421/10000000000000:ℚ), (11006129957/312500000000:ℚ)⟩, ⟨31, 16, -4⟩, ⟨352193184421, 312500000000, -5⟩, ⟨11006129957, 9765625000, -5⟩⟩, by decide +kernel⟩

private def power_3 : FarPower := ⟨(1/8:ℚ), ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_4 : FarPower := ⟨(163/128:ℚ), ⟨⟨(1466848807047/1000000000000:ℚ), (1833562781643/1250000000000:ℚ)⟩, ⟨163, 128, 0⟩, ⟨1466848807047, 1000000000000, 0⟩, ⟨1833562781643, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_5 : FarPower := ⟨(41/32:ℚ), ⟨⟨(1851421935527/1250000000000:ℚ), (3702847541851/2500000000000:ℚ)⟩, ⟨41, 32, 0⟩, ⟨1851421935527, 1250000000000, 0⟩, ⟨3702847541851, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def power_6 : FarPower := ⟨(23/32:ℚ), ⟨⟨(5924900585161/10000000000000:ℚ), (2962454205883/5000000000000:ℚ)⟩, ⟨23, 16, -1⟩, ⟨5924900585161, 5000000000000, -1⟩, ⟨2962454205883, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_7 : FarPower := ⟨(93/128:ℚ), ⟨⟨(1205459604087/2000000000000:ℚ), (301365286083/500000000000:ℚ)⟩, ⟨93, 64, -1⟩, ⟨1205459604087, 1000000000000, -1⟩, ⟨301365286083, 250000000000, -1⟩⟩, by decide +kernel⟩

private def power_8 : FarPower := ⟨(247/256:ℚ), ⟨⟨(2362135976133/2500000000000:ℚ), (1889709051431/2000000000000:ℚ)⟩, ⟨247, 128, -1⟩, ⟨2362135976133, 1250000000000, -1⟩, ⟨1889709051431, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_9 : FarPower := ⟨(249/256:ℚ), ⟨⟨(598130668463/625000000000:ℚ), (9570091756717/10000000000000:ℚ)⟩, ⟨249, 128, -1⟩, ⟨598130668463, 312500000000, -1⟩, ⟨9570091756717, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_10 : FarPower := ⟨(263/256:ℚ), ⟨⟨(10436840530059/10000000000000:ℚ), (1304605207033/1250000000000:ℚ)⟩, ⟨263, 256, 0⟩, ⟨10436840530059, 10000000000000, 0⟩, ⟨1304605207033, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_11 : FarPower := ⟨(265/256:ℚ), ⟨⟨(105629145113/100000000000:ℚ), (10562915971199/10000000000000:ℚ)⟩, ⟨265, 256, 0⟩, ⟨105629145113, 100000000000, 0⟩, ⟨10562915971199, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100101111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_2,power_3),(power_4,power_5),(power_6,power_7),(power_8,power_9),(power_10,power_11)]

private def far_node_0000100101111111 : UniformFarTree := .leaf (farRanges far_node_0000100101111111_ranges)

private theorem far_node_0000100101111111_valid : far_node_0000100101111111.Valid rect_0000100101111111 := farRanges_valid rect_0000100101111111 far_node_0000100101111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010010111111 : UniformFarTree := .split true far_node_0000100101111110 far_node_0000100101111111

private theorem far_node_000010010111111_valid : far_node_000010010111111.Valid rect_000010010111111 := ⟨far_node_0000100101111110_valid, far_node_0000100101111111_valid⟩

private def far_node_00001001011111 : UniformFarTree := .split false far_node_000010010111110 far_node_000010010111111

private theorem far_node_00001001011111_valid : far_node_00001001011111.Valid rect_00001001011111 := ⟨far_node_000010010111110_valid, far_node_000010010111111_valid⟩

private def far_node_0000100101111 : UniformFarTree := .split true far_node_00001001011110 far_node_00001001011111

private theorem far_node_0000100101111_valid : far_node_0000100101111.Valid rect_0000100101111 := ⟨far_node_00001001011110_valid, far_node_00001001011111_valid⟩

private def far_node_000010010111 : UniformFarTree := .split false far_node_0000100101110 far_node_0000100101111

private theorem far_node_000010010111_valid : far_node_000010010111.Valid rect_000010010111 := ⟨far_node_0000100101110_valid, far_node_0000100101111_valid⟩

private def far_node_00001001011 : UniformFarTree := .split true far_node_000010010110 far_node_000010010111

private theorem far_node_00001001011_valid : far_node_00001001011.Valid rect_00001001011 := ⟨far_node_000010010110_valid, far_node_000010010111_valid⟩

private def far_node_0000100101 : UniformFarTree := .split false far_node_00001001010 far_node_00001001011

private theorem far_node_0000100101_valid : far_node_0000100101.Valid rect_0000100101 := ⟨far_node_00001001010_valid, far_node_00001001011_valid⟩

private def far_node_000010010 : UniformFarTree := .split true far_node_0000100100 far_node_0000100101

private theorem far_node_000010010_valid : far_node_000010010.Valid rect_000010010 := ⟨far_node_0000100100_valid, far_node_0000100101_valid⟩

private def rect_000010011 : RayRectangle := (rect_00001001.half false true)

private def rect_0000100110 : RayRectangle := (rect_000010011.half true false)

private def rect_00001001100 : RayRectangle := (rect_0000100110.half false false)

private def far_node_00001001100 : UniformFarTree := .excluded

private theorem far_node_00001001100_valid : far_node_00001001100.Valid rect_00001001100 := by decide +kernel

private def rect_00001001101 : RayRectangle := (rect_0000100110.half false true)

private def rect_000010011010 : RayRectangle := (rect_00001001101.half true false)

private def far_node_000010011010 : UniformFarTree := .excluded

private theorem far_node_000010011010_valid : far_node_000010011010.Valid rect_000010011010 := by decide +kernel

private def rect_000010011011 : RayRectangle := (rect_00001001101.half true true)

private def rect_0000100110110 : RayRectangle := (rect_000010011011.half false false)

private def far_node_0000100110110 : UniformFarTree := .excluded

private theorem far_node_0000100110110_valid : far_node_0000100110110.Valid rect_0000100110110 := by decide +kernel

private def rect_0000100110111 : RayRectangle := (rect_000010011011.half false true)

private def rect_00001001101110 : RayRectangle := (rect_0000100110111.half true false)

private def far_node_00001001101110 : UniformFarTree := .excluded

private theorem far_node_00001001101110_valid : far_node_00001001101110.Valid rect_00001001101110 := by decide +kernel

private def rect_00001001101111 : RayRectangle := (rect_0000100110111.half true true)

private def rect_000010011011110 : RayRectangle := (rect_00001001101111.half false false)

private def far_node_000010011011110 : UniformFarTree := .excluded

private theorem far_node_000010011011110_valid : far_node_000010011011110.Valid rect_000010011011110 := by decide +kernel

private def rect_000010011011111 : RayRectangle := (rect_00001001101111.half false true)

private def rect_0000100110111110 : RayRectangle := (rect_000010011011111.half true false)

private def far_node_0000100110111110 : UniformFarTree := .excluded

private theorem far_node_0000100110111110_valid : far_node_0000100110111110.Valid rect_0000100110111110 := by decide +kernel

private def rect_0000100110111111 : RayRectangle := (rect_000010011011111.half true true)

private def power_12 : FarPower := ⟨(47/256:ℚ), ⟨⟨(42571727959/625000000000:ℚ), (8718749/128000000:ℚ)⟩, ⟨47, 32, -3⟩, ⟨42571727959, 39062500000, -4⟩, ⟨8718749, 8000000, -4⟩⟩, by decide +kernel⟩

private def power_13 : FarPower := ⟨(3/16:ℚ), ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩, by decide +kernel⟩

private def power_14 : FarPower := ⟨(23/256:ℚ), ⟨⟨(219440078271/10000000000000:ℚ), (214299017/9765625000:ℚ)⟩, ⟨23, 16, -4⟩, ⟨219440078271, 156250000000, -6⟩, ⟨1714392136, 1220703125, -6⟩⟩, by decide +kernel⟩

private def power_15 : FarPower := ⟨(3/32:ℚ), ⟨⟨(23475317899/1000000000000:ℚ), (234755401763/10000000000000:ℚ)⟩, ⟨3, 2, -4⟩, ⟨23475317899, 15625000000, -6⟩, ⟨234755401763, 156250000000, -6⟩⟩, by decide +kernel⟩

private def power_16 : FarPower := ⟨(231/256:ℚ), ⟨⟨(1699402470929/2000000000000:ℚ), (2124253961813/2500000000000:ℚ)⟩, ⟨231, 128, -1⟩, ⟨1699402470929, 1000000000000, -1⟩, ⟨2124253961813, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_17 : FarPower := ⟨(233/256:ℚ), ⟨⟨(8613908647009/10000000000000:ℚ), (8613911890631/10000000000000:ℚ)⟩, ⟨233, 128, -1⟩, ⟨8613908647009, 5000000000000, -1⟩, ⟨8613911890631, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_18 : FarPower := ⟨(279/256:ℚ), ⟨⟨(11460955402959/10000000000000:ℚ), (2292191869421/2000000000000:ℚ)⟩, ⟨279, 256, 0⟩, ⟨11460955402959, 10000000000000, 0⟩, ⟨2292191869421, 2000000000000, 0⟩⟩, by decide +kernel⟩

private def power_19 : FarPower := ⟨(281/256:ℚ), ⟨⟨(5795722159637/5000000000000:ℚ), (1448931079939/1250000000000:ℚ)⟩, ⟨281, 256, 0⟩, ⟨5795722159637, 5000000000000, 0⟩, ⟨1448931079939, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100110111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_12,power_13),(power_14,power_15),(power_4,power_5),(power_6,power_7),(power_16,power_17),(power_18,power_19)]

private def far_node_0000100110111111 : UniformFarTree := .leaf (farRanges far_node_0000100110111111_ranges)

private theorem far_node_0000100110111111_valid : far_node_0000100110111111.Valid rect_0000100110111111 := farRanges_valid rect_0000100110111111 far_node_0000100110111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011011111 : UniformFarTree := .split true far_node_0000100110111110 far_node_0000100110111111

private theorem far_node_000010011011111_valid : far_node_000010011011111.Valid rect_000010011011111 := ⟨far_node_0000100110111110_valid, far_node_0000100110111111_valid⟩

private def far_node_00001001101111 : UniformFarTree := .split false far_node_000010011011110 far_node_000010011011111

private theorem far_node_00001001101111_valid : far_node_00001001101111.Valid rect_00001001101111 := ⟨far_node_000010011011110_valid, far_node_000010011011111_valid⟩

private def far_node_0000100110111 : UniformFarTree := .split true far_node_00001001101110 far_node_00001001101111

private theorem far_node_0000100110111_valid : far_node_0000100110111.Valid rect_0000100110111 := ⟨far_node_00001001101110_valid, far_node_00001001101111_valid⟩

private def far_node_000010011011 : UniformFarTree := .split false far_node_0000100110110 far_node_0000100110111

private theorem far_node_000010011011_valid : far_node_000010011011.Valid rect_000010011011 := ⟨far_node_0000100110110_valid, far_node_0000100110111_valid⟩

private def far_node_00001001101 : UniformFarTree := .split true far_node_000010011010 far_node_000010011011

private theorem far_node_00001001101_valid : far_node_00001001101.Valid rect_00001001101 := ⟨far_node_000010011010_valid, far_node_000010011011_valid⟩

private def far_node_0000100110 : UniformFarTree := .split false far_node_00001001100 far_node_00001001101

private theorem far_node_0000100110_valid : far_node_0000100110.Valid rect_0000100110 := ⟨far_node_00001001100_valid, far_node_00001001101_valid⟩

private def rect_0000100111 : RayRectangle := (rect_000010011.half true true)

private def rect_00001001110 : RayRectangle := (rect_0000100111.half false false)

private def rect_000010011100 : RayRectangle := (rect_00001001110.half true false)

private def rect_0000100111000 : RayRectangle := (rect_000010011100.half false false)

private def far_node_0000100111000 : UniformFarTree := .excluded

private theorem far_node_0000100111000_valid : far_node_0000100111000.Valid rect_0000100111000 := by decide +kernel

private def rect_0000100111001 : RayRectangle := (rect_000010011100.half false true)

private def rect_00001001110010 : RayRectangle := (rect_0000100111001.half true false)

private def far_node_00001001110010 : UniformFarTree := .excluded

private theorem far_node_00001001110010_valid : far_node_00001001110010.Valid rect_00001001110010 := by decide +kernel

private def rect_00001001110011 : RayRectangle := (rect_0000100111001.half true true)

private def rect_000010011100110 : RayRectangle := (rect_00001001110011.half false false)

private def far_node_000010011100110 : UniformFarTree := .excluded

private theorem far_node_000010011100110_valid : far_node_000010011100110.Valid rect_000010011100110 := by decide +kernel

private def rect_000010011100111 : RayRectangle := (rect_00001001110011.half false true)

private def rect_0000100111001110 : RayRectangle := (rect_000010011100111.half true false)

private def far_node_0000100111001110 : UniformFarTree := .excluded

private theorem far_node_0000100111001110_valid : far_node_0000100111001110.Valid rect_0000100111001110 := by decide +kernel

private def rect_0000100111001111 : RayRectangle := (rect_000010011100111.half true true)

private def power_20 : FarPower := ⟨(43/256:ℚ), ⟨⟨(295791066441/5000000000000:ℚ), (591586354377/10000000000000:ℚ)⟩, ⟨43, 32, -3⟩, ⟨295791066441, 156250000000, -5⟩, ⟨591586354377, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_21 : FarPower := ⟨(11/64:ℚ), ⟨⟨(613535475831/10000000000000:ℚ), (153384949391/2500000000000:ℚ)⟩, ⟨11, 8, -3⟩, ⟨613535475831, 312500000000, -5⟩, ⟨153384949391, 78125000000, -5⟩⟩, by decide +kernel⟩

private def power_22 : FarPower := ⟨(27/256:ℚ), ⟨⟨(282934813847/10000000000000:ℚ), (282937359529/10000000000000:ℚ)⟩, ⟨27, 16, -4⟩, ⟨282934813847, 156250000000, -6⟩, ⟨282937359529, 156250000000, -6⟩⟩, by decide +kernel⟩

private def power_23 : FarPower := ⟨(7/64:ℚ), ⟨⟨(18732672951/625000000000:ℚ), (37465677543/1250000000000:ℚ)⟩, ⟨7, 4, -4⟩, ⟨18732672951, 9765625000, -6⟩, ⟨37465677543, 19531250000, -6⟩⟩, by decide +kernel⟩

private def power_24 : FarPower := ⟨(239/256:ℚ), ⟨⟨(224202995609/250000000000:ℚ), (8968122289301/10000000000000:ℚ)⟩, ⟨239, 128, -1⟩, ⟨224202995609, 125000000000, -1⟩, ⟨8968122289301, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_25 : FarPower := ⟨(241/256:ℚ), ⟨⟨(9087357453823/10000000000000:ℚ), (9087359648623/10000000000000:ℚ)⟩, ⟨241, 128, -1⟩, ⟨9087357453823, 5000000000000, -1⟩, ⟨9087359648623, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_26 : FarPower := ⟨(271/256:ℚ), ⟨⟨(5472238234467/5000000000000:ℚ), (684029935107/625000000000:ℚ)⟩, ⟨271, 256, 0⟩, ⟨5472238234467, 5000000000000, 0⟩, ⟨684029935107, 625000000000, 0⟩⟩, by decide +kernel⟩

private def power_27 : FarPower := ⟨(273/256:ℚ), ⟨⟨(11072771393321/10000000000000:ℚ), (11072774240991/10000000000000:ℚ)⟩, ⟨273, 256, 0⟩, ⟨11072771393321, 10000000000000, 0⟩, ⟨11072774240991, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_20,power_21),(power_22,power_23),(power_4,power_5),(power_6,power_7),(power_24,power_25),(power_26,power_27)]

private def far_node_0000100111001111 : UniformFarTree := .leaf (farRanges far_node_0000100111001111_ranges)

private theorem far_node_0000100111001111_valid : far_node_0000100111001111.Valid rect_0000100111001111 := farRanges_valid rect_0000100111001111 far_node_0000100111001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011100111 : UniformFarTree := .split true far_node_0000100111001110 far_node_0000100111001111

private theorem far_node_000010011100111_valid : far_node_000010011100111.Valid rect_000010011100111 := ⟨far_node_0000100111001110_valid, far_node_0000100111001111_valid⟩

private def far_node_00001001110011 : UniformFarTree := .split false far_node_000010011100110 far_node_000010011100111

private theorem far_node_00001001110011_valid : far_node_00001001110011.Valid rect_00001001110011 := ⟨far_node_000010011100110_valid, far_node_000010011100111_valid⟩

private def far_node_0000100111001 : UniformFarTree := .split true far_node_00001001110010 far_node_00001001110011

private theorem far_node_0000100111001_valid : far_node_0000100111001.Valid rect_0000100111001 := ⟨far_node_00001001110010_valid, far_node_00001001110011_valid⟩

private def far_node_000010011100 : UniformFarTree := .split false far_node_0000100111000 far_node_0000100111001

private theorem far_node_000010011100_valid : far_node_000010011100.Valid rect_000010011100 := ⟨far_node_0000100111000_valid, far_node_0000100111001_valid⟩

private def rect_000010011101 : RayRectangle := (rect_00001001110.half true true)

private def rect_0000100111010 : RayRectangle := (rect_000010011101.half false false)

private def rect_00001001110100 : RayRectangle := (rect_0000100111010.half true false)

private def rect_000010011101000 : RayRectangle := (rect_00001001110100.half false false)

private def far_node_000010011101000 : UniformFarTree := .excluded

private theorem far_node_000010011101000_valid : far_node_000010011101000.Valid rect_000010011101000 := by decide +kernel

private def rect_000010011101001 : RayRectangle := (rect_00001001110100.half false true)

private def rect_0000100111010010 : RayRectangle := (rect_000010011101001.half true false)

private def far_node_0000100111010010 : UniformFarTree := .excluded

private theorem far_node_0000100111010010_valid : far_node_0000100111010010.Valid rect_0000100111010010 := by decide +kernel

private def rect_0000100111010011 : RayRectangle := (rect_000010011101001.half true true)

private def power_28 : FarPower := ⟨(41/256:ℚ), ⟨⟨(109713659189/2000000000000:ℚ), (109714463001/2000000000000:ℚ)⟩, ⟨41, 32, -3⟩, ⟨109713659189, 62500000000, -5⟩, ⟨109714463001, 62500000000, -5⟩⟩, by decide +kernel⟩

private def power_29 : FarPower := ⟨(21/128:ℚ), ⟨⟨(284962717857/5000000000000:ℚ), (56992955631/1000000000000:ℚ)⟩, ⟨21, 16, -3⟩, ⟨284962717857, 156250000000, -5⟩, ⟨56992955631, 31250000000, -5⟩⟩, by decide +kernel⟩

private def power_30 : FarPower := ⟨(29/256:ℚ), ⟨⟨(15843259523/500000000000:ℚ), (63373590171/2000000000000:ℚ)⟩, ⟨29, 16, -4⟩, ⟨15843259523, 15625000000, -5⟩, ⟨63373590171, 62500000000, -5⟩⟩, by decide +kernel⟩

private def power_31 : FarPower := ⟨(15/128:ℚ), ⟨⟨(83589239239/2500000000000:ℚ), (33435982439/1000000000000:ℚ)⟩, ⟨15, 8, -4⟩, ⟨83589239239, 78125000000, -5⟩, ⟨33435982439, 31250000000, -5⟩⟩, by decide +kernel⟩

private def power_32 : FarPower := ⟨(243/256:ℚ), ⟨⟨(9207175331113/10000000000000:ℚ), (115089715631/125000000000:ℚ)⟩, ⟨243, 128, -1⟩, ⟨9207175331113, 5000000000000, -1⟩, ⟨115089715631, 62500000000, -1⟩⟩, by decide +kernel⟩

private def power_33 : FarPower := ⟨(245/256:ℚ), ⟨⟨(4663785734659/5000000000000:ℚ), (233189327699/250000000000:ℚ)⟩, ⟨245, 128, -1⟩, ⟨4663785734659, 2500000000000, -1⟩, ⟨233189327699, 125000000000, -1⟩⟩, by decide +kernel⟩

private def power_34 : FarPower := ⟨(267/256:ℚ), ⟨⟨(10689546317183/10000000000000:ℚ), (427581924643/400000000000:ℚ)⟩, ⟨267, 256, 0⟩, ⟨10689546317183, 10000000000000, 0⟩, ⟨427581924643, 400000000000, 0⟩⟩, by decide +kernel⟩

private def power_35 : FarPower := ⟨(269/256:ℚ), ⟨⟨(10816734209641/10000000000000:ℚ), (5408368176413/5000000000000:ℚ)⟩, ⟨269, 256, 0⟩, ⟨10816734209641, 10000000000000, 0⟩, ⟨5408368176413, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_28,power_29),(power_30,power_31),(power_4,power_5),(power_6,power_7),(power_32,power_33),(power_34,power_35)]

private def far_node_0000100111010011 : UniformFarTree := .leaf (farRanges far_node_0000100111010011_ranges)

private theorem far_node_0000100111010011_valid : far_node_0000100111010011.Valid rect_0000100111010011 := farRanges_valid rect_0000100111010011 far_node_0000100111010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011101001 : UniformFarTree := .split true far_node_0000100111010010 far_node_0000100111010011

private theorem far_node_000010011101001_valid : far_node_000010011101001.Valid rect_000010011101001 := ⟨far_node_0000100111010010_valid, far_node_0000100111010011_valid⟩

private def far_node_00001001110100 : UniformFarTree := .split false far_node_000010011101000 far_node_000010011101001

private theorem far_node_00001001110100_valid : far_node_00001001110100.Valid rect_00001001110100 := ⟨far_node_000010011101000_valid, far_node_000010011101001_valid⟩

private def rect_00001001110101 : RayRectangle := (rect_0000100111010.half true true)

private def rect_000010011101010 : RayRectangle := (rect_00001001110101.half false false)

private def rect_0000100111010100 : RayRectangle := (rect_000010011101010.half true false)

private def far_node_0000100111010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_28),(power_31,power_2),(power_4,power_5),(power_6,power_7),(power_33,power_8),(power_11,power_34)]

private def far_node_0000100111010100 : UniformFarTree := .leaf (farRanges far_node_0000100111010100_ranges)

private theorem far_node_0000100111010100_valid : far_node_0000100111010100.Valid rect_0000100111010100 := farRanges_valid rect_0000100111010100 far_node_0000100111010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000100111010101 : RayRectangle := (rect_000010011101010.half true true)

private def power_36 : FarPower := ⟨(327/256:ℚ), ⟨⟨(14739867875591/10000000000000:ℚ), (7369941153931/5000000000000:ℚ)⟩, ⟨327, 256, 0⟩, ⟨14739867875591, 10000000000000, 0⟩, ⟨7369941153931, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_37 : FarPower := ⟨(329/256:ℚ), ⟨⟨(7441505367241/5000000000000:ℚ), (1488302566991/1000000000000:ℚ)⟩, ⟨329, 256, 0⟩, ⟨7441505367241, 5000000000000, 0⟩, ⟨1488302566991, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def power_38 : FarPower := ⟨(183/256:ℚ), ⟨⟨(5873945065771/10000000000000:ℚ), (1468488238277/2500000000000:ℚ)⟩, ⟨183, 128, -1⟩, ⟨5873945065771, 5000000000000, -1⟩, ⟨1468488238277, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_39 : FarPower := ⟨(185/256:ℚ), ⟨⟨(1494004589561/2500000000000:ℚ), (1494006530703/2500000000000:ℚ)⟩, ⟨185, 128, -1⟩, ⟨1494004589561, 1250000000000, -1⟩, ⟨1494006530703, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_40 : FarPower := ⟨(123/128:ℚ), ⟨⟨(9387985771657/10000000000000:ℚ), (9387987267951/10000000000000:ℚ)⟩, ⟨123, 64, -1⟩, ⟨9387985771657, 5000000000000, -1⟩, ⟨9387987267951, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_41 : FarPower := ⟨(31/32:ℚ), ⟨⟨(4754622812989/5000000000000:ℚ), (4754623416803/5000000000000:ℚ)⟩, ⟨31, 16, -1⟩, ⟨4754622812989, 2500000000000, -1⟩, ⟨4754623416803, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_42 : FarPower := ⟨(33/32:ℚ), ⟨⟨(5249903841623/5000000000000:ℚ), (2099961795127/2000000000000:ℚ)⟩, ⟨33, 32, 0⟩, ⟨5249903841623, 5000000000000, 0⟩, ⟨2099961795127, 2000000000000, 0⟩⟩, by decide +kernel⟩

private def power_43 : FarPower := ⟨(133/128:ℚ), ⟨⟨(1328270099403/1250000000000:ℚ), (10626162423957/10000000000000:ℚ)⟩, ⟨133, 128, 0⟩, ⟨1328270099403, 1250000000000, 0⟩, ⟨10626162423957, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_28),(power_2,power_3),(power_36,power_37),(power_38,power_39),(power_40,power_41),(power_42,power_43)]

private def far_node_0000100111010101 : UniformFarTree := .leaf (farRanges far_node_0000100111010101_ranges)

private theorem far_node_0000100111010101_valid : far_node_0000100111010101.Valid rect_0000100111010101 := farRanges_valid rect_0000100111010101 far_node_0000100111010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011101010 : UniformFarTree := .split true far_node_0000100111010100 far_node_0000100111010101

private theorem far_node_000010011101010_valid : far_node_000010011101010.Valid rect_000010011101010 := ⟨far_node_0000100111010100_valid, far_node_0000100111010101_valid⟩

private def rect_000010011101011 : RayRectangle := (rect_00001001110101.half false true)

private def power_44 : FarPower := ⟨(165/128:ℚ), ⟨⟨(7477386732611/5000000000000:ℚ), (14954788654211/10000000000000:ℚ)⟩, ⟨165, 128, 0⟩, ⟨7477386732611, 5000000000000, 0⟩, ⟨14954788654211, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_45 : FarPower := ⟨(91/128:ℚ), ⟨⟨(232926086699/400000000000:ℚ), (5823160114241/10000000000000:ℚ)⟩, ⟨91, 64, -1⟩, ⟨232926086699, 200000000000, -1⟩, ⟨5823160114241, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_46 : FarPower := ⟨(61/64:ℚ), ⟨⟨(9267301240879/10000000000000:ℚ), (1853460604109/2000000000000:ℚ)⟩, ⟨61, 32, -1⟩, ⟨9267301240879, 5000000000000, -1⟩, ⟨1853460604109, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_47 : FarPower := ⟨(67/64:ℚ), ⟨⟨(21506141721/20000000000:ℚ), (2688268207719/2500000000000:ℚ)⟩, ⟨67, 64, 0⟩, ⟨21506141721, 20000000000, 0⟩, ⟨2688268207719, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010011101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_28,power_29),(power_31,power_3),(power_36,power_44),(power_45,power_39),(power_46,power_8),(power_11,power_47)]

private def far_node_000010011101011 : UniformFarTree := .leaf (farRanges far_node_000010011101011_ranges)

private theorem far_node_000010011101011_valid : far_node_000010011101011.Valid rect_000010011101011 := farRanges_valid rect_000010011101011 far_node_000010011101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001110101 : UniformFarTree := .split false far_node_000010011101010 far_node_000010011101011

private theorem far_node_00001001110101_valid : far_node_00001001110101.Valid rect_00001001110101 := ⟨far_node_000010011101010_valid, far_node_000010011101011_valid⟩

private def far_node_0000100111010 : UniformFarTree := .split true far_node_00001001110100 far_node_00001001110101

private theorem far_node_0000100111010_valid : far_node_0000100111010.Valid rect_0000100111010 := ⟨far_node_00001001110100_valid, far_node_00001001110101_valid⟩

private def rect_0000100111011 : RayRectangle := (rect_000010011101.half false true)

private def rect_00001001110110 : RayRectangle := (rect_0000100111011.half true false)

private def rect_000010011101100 : RayRectangle := (rect_00001001110110.half false false)

private def rect_0000100111011000 : RayRectangle := (rect_000010011101100.half true false)

private def far_node_0000100111011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_20),(power_23,power_30),(power_4,power_5),(power_6,power_7),(power_25,power_32),(power_35,power_26)]

private def far_node_0000100111011000 : UniformFarTree := .leaf (farRanges far_node_0000100111011000_ranges)

private theorem far_node_0000100111011000_valid : far_node_0000100111011000.Valid rect_0000100111011000 := farRanges_valid rect_0000100111011000 far_node_0000100111011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000100111011001 : RayRectangle := (rect_000010011101100.half true true)

private def power_48 : FarPower := ⟨(121/128:ℚ), ⟨⟨(1143399248277/1250000000000:ℚ), (9147196043961/10000000000000:ℚ)⟩, ⟨121, 64, -1⟩, ⟨1143399248277, 625000000000, -1⟩, ⟨9147196043961, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_49 : FarPower := ⟨(135/128:ℚ), ⟨⟨(1088053615021/1000000000000:ℚ), (10880538467529/10000000000000:ℚ)⟩, ⟨135, 128, 0⟩, ⟨1088053615021, 1000000000000, 0⟩, ⟨10880538467529, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_20),(power_30,power_31),(power_36,power_37),(power_38,power_39),(power_48,power_46),(power_47,power_49)]

private def far_node_0000100111011001 : UniformFarTree := .leaf (farRanges far_node_0000100111011001_ranges)

private theorem far_node_0000100111011001_valid : far_node_0000100111011001.Valid rect_0000100111011001 := farRanges_valid rect_0000100111011001 far_node_0000100111011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011101100 : UniformFarTree := .split true far_node_0000100111011000 far_node_0000100111011001

private theorem far_node_000010011101100_valid : far_node_000010011101100.Valid rect_000010011101100 := ⟨far_node_0000100111011000_valid, far_node_0000100111011001_valid⟩

private def rect_000010011101101 : RayRectangle := (rect_00001001110110.half false true)

private def power_50 : FarPower := ⟨(15/16:ℚ), ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩, by decide +kernel⟩

private def power_51 : FarPower := ⟨(17/16:ℚ), ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010011101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_20,power_21),(power_23,power_31),(power_36,power_44),(power_45,power_39),(power_50,power_32),(power_35,power_51)]

private def far_node_000010011101101 : UniformFarTree := .leaf (farRanges far_node_000010011101101_ranges)

private theorem far_node_000010011101101_valid : far_node_000010011101101.Valid rect_000010011101101 := farRanges_valid rect_000010011101101 far_node_000010011101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001110110 : UniformFarTree := .split false far_node_000010011101100 far_node_000010011101101

private theorem far_node_00001001110110_valid : far_node_00001001110110.Valid rect_00001001110110 := ⟨far_node_000010011101100_valid, far_node_000010011101101_valid⟩

private def rect_00001001110111 : RayRectangle := (rect_0000100111011.half true true)

private def rect_000010011101110 : RayRectangle := (rect_00001001110111.half false false)

private def power_52 : FarPower := ⟨(331/256:ℚ), ⟨⟨(7513331757981/5000000000000:ℚ), (15026678959833/10000000000000:ℚ)⟩, ⟨331, 256, 0⟩, ⟨7513331757981, 5000000000000, 0⟩, ⟨15026678959833, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_53 : FarPower := ⟨(181/256:ℚ), ⟨⟨(230900890421/400000000000:ℚ), (1154506053083/2000000000000:ℚ)⟩, ⟨181, 128, -1⟩, ⟨230900890421, 200000000000, -1⟩, ⟨1154506053083, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_000010011101110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_20),(power_31,power_3),(power_5,power_52),(power_53,power_6),(power_32,power_40),(power_43,power_35)]

private def far_node_000010011101110 : UniformFarTree := .leaf (farRanges far_node_000010011101110_ranges)

private theorem far_node_000010011101110_valid : far_node_000010011101110.Valid rect_000010011101110 := farRanges_valid rect_000010011101110 far_node_000010011101110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010011101111 : RayRectangle := (rect_00001001110111.half false true)

private def power_54 : FarPower := ⟨(83/64:ℚ), ⟨⟨(3019736145383/2000000000000:ℚ), (15098696426989/10000000000000:ℚ)⟩, ⟨83, 64, 0⟩, ⟨3019736145383, 2000000000000, 0⟩, ⟨15098696426989, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_55 : FarPower := ⟨(45/64:ℚ), ⟨⟨(357628482379/625000000000:ℚ), (89407246559/156250000000:ℚ)⟩, ⟨45, 32, -1⟩, ⟨357628482379, 312500000000, -1⟩, ⟨89407246559, 78125000000, -1⟩⟩, by decide +kernel⟩

private def far_node_000010011101111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_20,power_21),(power_31,power_3),(power_37,power_54),(power_55,power_38),(power_48,power_33),(power_34,power_49)]

private def far_node_000010011101111 : UniformFarTree := .leaf (farRanges far_node_000010011101111_ranges)

private theorem far_node_000010011101111_valid : far_node_000010011101111.Valid rect_000010011101111 := farRanges_valid rect_000010011101111 far_node_000010011101111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001110111 : UniformFarTree := .split false far_node_000010011101110 far_node_000010011101111

private theorem far_node_00001001110111_valid : far_node_00001001110111.Valid rect_00001001110111 := ⟨far_node_000010011101110_valid, far_node_000010011101111_valid⟩

private def far_node_0000100111011 : UniformFarTree := .split true far_node_00001001110110 far_node_00001001110111

private theorem far_node_0000100111011_valid : far_node_0000100111011.Valid rect_0000100111011 := ⟨far_node_00001001110110_valid, far_node_00001001110111_valid⟩

private def far_node_000010011101 : UniformFarTree := .split false far_node_0000100111010 far_node_0000100111011

private theorem far_node_000010011101_valid : far_node_000010011101.Valid rect_000010011101 := ⟨far_node_0000100111010_valid, far_node_0000100111011_valid⟩

private def far_node_00001001110 : UniformFarTree := .split true far_node_000010011100 far_node_000010011101

private theorem far_node_00001001110_valid : far_node_00001001110.Valid rect_00001001110 := ⟨far_node_000010011100_valid, far_node_000010011101_valid⟩

private def rect_00001001111 : RayRectangle := (rect_0000100111.half false true)

private def rect_000010011110 : RayRectangle := (rect_00001001111.half true false)

private def rect_0000100111100 : RayRectangle := (rect_000010011110.half false false)

private def rect_00001001111000 : RayRectangle := (rect_0000100111100.half true false)

private def rect_000010011110000 : RayRectangle := (rect_00001001111000.half false false)

private def far_node_000010011110000 : UniformFarTree := .excluded

private theorem far_node_000010011110000_valid : far_node_000010011110000.Valid rect_000010011110000 := by decide +kernel

private def rect_000010011110001 : RayRectangle := (rect_00001001111000.half false true)

private def rect_0000100111100010 : RayRectangle := (rect_000010011110001.half true false)

private def far_node_0000100111100010 : UniformFarTree := .excluded

private theorem far_node_0000100111100010_valid : far_node_0000100111100010.Valid rect_0000100111100010 := by decide +kernel

private def rect_0000100111100011 : RayRectangle := (rect_000010011110001.half true true)

private def power_56 : FarPower := ⟨(45/256:ℚ), ⟨⟨(317891323617/5000000000000:ℚ), (635787068523/10000000000000:ℚ)⟩, ⟨45, 32, -3⟩, ⟨317891323617, 312500000000, -4⟩, ⟨635787068523, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_57 : FarPower := ⟨(23/128:ℚ), ⟨⟨(164580229739/2500000000000:ℚ), (658325439101/10000000000000:ℚ)⟩, ⟨23, 16, -3⟩, ⟨164580229739, 156250000000, -4⟩, ⟨658325439101, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_58 : FarPower := ⟨(25/256:ℚ), ⟨⟨(250444177591/10000000000000:ℚ), (6261162701/250000000000:ℚ)⟩, ⟨25, 16, -4⟩, ⟨250444177591, 156250000000, -6⟩, ⟨6261162701, 3906250000, -6⟩⟩, by decide +kernel⟩

private def power_59 : FarPower := ⟨(13/128:ℚ), ⟨⟨(133253361479/5000000000000:ℚ), (133254580531/5000000000000:ℚ)⟩, ⟨13, 8, -4⟩, ⟨133253361479, 78125000000, -6⟩, ⟨133254580531, 78125000000, -6⟩⟩, by decide +kernel⟩

private def power_60 : FarPower := ⟨(235/256:ℚ), ⟨⟨(4365696687201/5000000000000:ℚ), (8731396363753/10000000000000:ℚ)⟩, ⟨235, 128, -1⟩, ⟨4365696687201, 2500000000000, -1⟩, ⟨8731396363753, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_61 : FarPower := ⟨(237/256:ℚ), ⟨⟨(884946445311/1000000000000:ℚ), (88494671829/100000000000:ℚ)⟩, ⟨237, 128, -1⟩, ⟨884946445311, 500000000000, -1⟩, ⟨88494671829, 50000000000, -1⟩⟩, by decide +kernel⟩

private def power_62 : FarPower := ⟨(275/256:ℚ), ⟨⟨(5600808649369/5000000000000:ℚ), (11201620506601/10000000000000:ℚ)⟩, ⟨275, 256, 0⟩, ⟨5600808649369, 5000000000000, 0⟩, ⟨11201620506601, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_63 : FarPower := ⟨(277/256:ℚ), ⟨⟨(5665506259247/5000000000000:ℚ), (1416377011481/1250000000000:ℚ)⟩, ⟨277, 256, 0⟩, ⟨5665506259247, 5000000000000, 0⟩, ⟨1416377011481, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_56,power_57),(power_58,power_59),(power_4,power_5),(power_6,power_7),(power_60,power_61),(power_62,power_63)]

private def far_node_0000100111100011 : UniformFarTree := .leaf (farRanges far_node_0000100111100011_ranges)

private theorem far_node_0000100111100011_valid : far_node_0000100111100011.Valid rect_0000100111100011 := farRanges_valid rect_0000100111100011 far_node_0000100111100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011110001 : UniformFarTree := .split true far_node_0000100111100010 far_node_0000100111100011

private theorem far_node_000010011110001_valid : far_node_000010011110001.Valid rect_000010011110001 := ⟨far_node_0000100111100010_valid, far_node_0000100111100011_valid⟩

private def far_node_00001001111000 : UniformFarTree := .split false far_node_000010011110000 far_node_000010011110001

private theorem far_node_00001001111000_valid : far_node_00001001111000.Valid rect_00001001111000 := ⟨far_node_000010011110000_valid, far_node_000010011110001_valid⟩

private def rect_00001001111001 : RayRectangle := (rect_0000100111100.half true true)

private def rect_000010011110010 : RayRectangle := (rect_00001001111001.half false false)

private def rect_0000100111100100 : RayRectangle := (rect_000010011110010.half true false)

private def far_node_0000100111100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_56),(power_59,power_22),(power_4,power_5),(power_6,power_7),(power_61,power_24),(power_27,power_62)]

private def far_node_0000100111100100 : UniformFarTree := .leaf (farRanges far_node_0000100111100100_ranges)

private theorem far_node_0000100111100100_valid : far_node_0000100111100100.Valid rect_0000100111100100 := farRanges_valid rect_0000100111100100 far_node_0000100111100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000100111100101 : RayRectangle := (rect_000010011110010.half true true)

private def power_64 : FarPower := ⟨(119/128:ℚ), ⟨⟨(222717980747/250000000000:ℚ), (8908721827907/10000000000000:ℚ)⟩, ⟨119, 64, -1⟩, ⟨222717980747, 125000000000, -1⟩, ⟨8908721827907, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_65 : FarPower := ⟨(137/128:ℚ), ⟨⟨(2784281394493/2500000000000:ℚ), (2784282151269/2500000000000:ℚ)⟩, ⟨137, 128, 0⟩, ⟨2784281394493, 2500000000000, 0⟩, ⟨2784282151269, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_56),(power_22,power_23),(power_36,power_37),(power_38,power_39),(power_64,power_50),(power_51,power_65)]

private def far_node_0000100111100101 : UniformFarTree := .leaf (farRanges far_node_0000100111100101_ranges)

private theorem far_node_0000100111100101_valid : far_node_0000100111100101.Valid rect_0000100111100101 := farRanges_valid rect_0000100111100101 far_node_0000100111100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011110010 : UniformFarTree := .split true far_node_0000100111100100 far_node_0000100111100101

private theorem far_node_000010011110010_valid : far_node_000010011110010.Valid rect_000010011110010 := ⟨far_node_0000100111100100_valid, far_node_0000100111100101_valid⟩

private def rect_000010011110011 : RayRectangle := (rect_00001001111001.half false true)

private def power_66 : FarPower := ⟨(59/64:ℚ), ⟨⟨(8790355749093/10000000000000:ℚ), (351614344373/400000000000:ℚ)⟩, ⟨59, 32, -1⟩, ⟨8790355749093, 5000000000000, -1⟩, ⟨351614344373, 200000000000, -1⟩⟩, by decide +kernel⟩

private def power_67 : FarPower := ⟨(69/64:ℚ), ⟨⟨(5633123173911/5000000000000:ℚ), (1408281217221/1250000000000:ℚ)⟩, ⟨69, 64, 0⟩, ⟨5633123173911, 5000000000000, 0⟩, ⟨1408281217221, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010011110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_56,power_57),(power_59,power_23),(power_36,power_44),(power_45,power_39),(power_66,power_24),(power_27,power_67)]

private def far_node_000010011110011 : UniformFarTree := .leaf (farRanges far_node_000010011110011_ranges)

private theorem far_node_000010011110011_valid : far_node_000010011110011.Valid rect_000010011110011 := farRanges_valid rect_000010011110011 far_node_000010011110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001111001 : UniformFarTree := .split false far_node_000010011110010 far_node_000010011110011

private theorem far_node_00001001111001_valid : far_node_00001001111001.Valid rect_00001001111001 := ⟨far_node_000010011110010_valid, far_node_000010011110011_valid⟩

private def far_node_0000100111100 : UniformFarTree := .split true far_node_00001001111000 far_node_00001001111001

private theorem far_node_0000100111100_valid : far_node_0000100111100.Valid rect_0000100111100 := ⟨far_node_00001001111000_valid, far_node_00001001111001_valid⟩

private def rect_0000100111101 : RayRectangle := (rect_000010011110.half false true)

private def rect_00001001111010 : RayRectangle := (rect_0000100111101.half true false)

private def rect_000010011110100 : RayRectangle := (rect_00001001111010.half false false)

private def rect_0000100111101000 : RayRectangle := (rect_000010011110100.half true false)

private def far_node_0000100111101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_12),(power_15,power_58),(power_4,power_5),(power_6,power_7),(power_17,power_60),(power_63,power_18)]

private def far_node_0000100111101000 : UniformFarTree := .leaf (farRanges far_node_0000100111101000_ranges)

private theorem far_node_0000100111101000_valid : far_node_0000100111101000.Valid rect_0000100111101000 := farRanges_valid rect_0000100111101000 far_node_0000100111101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000100111101001 : RayRectangle := (rect_000010011110100.half true true)

private def power_68 : FarPower := ⟨(117/128:ℚ), ⟨⟨(8672577587149/10000000000000:ℚ), (8672580704297/10000000000000:ℚ)⟩, ⟨117, 64, -1⟩, ⟨8672577587149, 5000000000000, -1⟩, ⟨8672580704297, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_69 : FarPower := ⟨(139/128:ℚ), ⟨⟨(11395915605081/10000000000000:ℚ), (11395919363169/10000000000000:ℚ)⟩, ⟨139, 128, 0⟩, ⟨11395915605081, 10000000000000, 0⟩, ⟨11395919363169, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000100111101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_12),(power_58,power_59),(power_36,power_37),(power_38,power_39),(power_68,power_66),(power_67,power_69)]

private def far_node_0000100111101001 : UniformFarTree := .leaf (farRanges far_node_0000100111101001_ranges)

private theorem far_node_0000100111101001_valid : far_node_0000100111101001.Valid rect_0000100111101001 := farRanges_valid rect_0000100111101001 far_node_0000100111101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010011110100 : UniformFarTree := .split true far_node_0000100111101000 far_node_0000100111101001

private theorem far_node_000010011110100_valid : far_node_000010011110100.Valid rect_000010011110100 := ⟨far_node_0000100111101000_valid, far_node_0000100111101001_valid⟩

private def rect_000010011110101 : RayRectangle := (rect_00001001111010.half false true)

private def power_70 : FarPower := ⟨(29/32:ℚ), ⟨⟨(2138846703807/2500000000000:ℚ), (8555390184003/10000000000000:ℚ)⟩, ⟨29, 16, -1⟩, ⟨2138846703807, 1250000000000, -1⟩, ⟨8555390184003, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_71 : FarPower := ⟨(35/32:ℚ), ⟨⟨(5763065854271/5000000000000:ℚ), (1440766980009/1250000000000:ℚ)⟩, ⟨35, 32, 0⟩, ⟨5763065854271, 5000000000000, 0⟩, ⟨1440766980009, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010011110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_12,power_13),(power_15,power_59),(power_36,power_44),(power_45,power_39),(power_70,power_60),(power_63,power_71)]

private def far_node_000010011110101 : UniformFarTree := .leaf (farRanges far_node_000010011110101_ranges)

private theorem far_node_000010011110101_valid : far_node_000010011110101.Valid rect_000010011110101 := farRanges_valid rect_000010011110101 far_node_000010011110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001111010 : UniformFarTree := .split false far_node_000010011110100 far_node_000010011110101

private theorem far_node_00001001111010_valid : far_node_00001001111010.Valid rect_00001001111010 := ⟨far_node_000010011110100_valid, far_node_000010011110101_valid⟩

private def rect_00001001111011 : RayRectangle := (rect_0000100111101.half true true)

private def rect_000010011110110 : RayRectangle := (rect_00001001111011.half false false)

private def far_node_000010011110110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_12),(power_59,power_23),(power_5,power_52),(power_53,power_6),(power_60,power_64),(power_65,power_63)]

private def far_node_000010011110110 : UniformFarTree := .leaf (farRanges far_node_000010011110110_ranges)

private theorem far_node_000010011110110_valid : far_node_000010011110110.Valid rect_000010011110110 := farRanges_valid rect_000010011110110 far_node_000010011110110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010011110111 : RayRectangle := (rect_00001001111011.half false true)

private def far_node_000010011110111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_12,power_13),(power_59,power_23),(power_37,power_54),(power_55,power_38),(power_68,power_61),(power_62,power_69)]

private def far_node_000010011110111 : UniformFarTree := .leaf (farRanges far_node_000010011110111_ranges)

private theorem far_node_000010011110111_valid : far_node_000010011110111.Valid rect_000010011110111 := farRanges_valid rect_000010011110111 far_node_000010011110111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001111011 : UniformFarTree := .split false far_node_000010011110110 far_node_000010011110111

private theorem far_node_00001001111011_valid : far_node_00001001111011.Valid rect_00001001111011 := ⟨far_node_000010011110110_valid, far_node_000010011110111_valid⟩

private def far_node_0000100111101 : UniformFarTree := .split true far_node_00001001111010 far_node_00001001111011

private theorem far_node_0000100111101_valid : far_node_0000100111101.Valid rect_0000100111101 := ⟨far_node_00001001111010_valid, far_node_00001001111011_valid⟩

private def far_node_000010011110 : UniformFarTree := .split false far_node_0000100111100 far_node_0000100111101

private theorem far_node_000010011110_valid : far_node_000010011110.Valid rect_000010011110 := ⟨far_node_0000100111100_valid, far_node_0000100111101_valid⟩

private def rect_000010011111 : RayRectangle := (rect_00001001111.half true true)

private def rect_0000100111110 : RayRectangle := (rect_000010011111.half false false)

private def rect_00001001111100 : RayRectangle := (rect_0000100111110.half true false)

private def rect_000010011111000 : RayRectangle := (rect_00001001111100.half false false)

private def far_node_000010011111000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_56),(power_23,power_31),(power_5,power_52),(power_53,power_6),(power_24,power_48),(power_49,power_27)]

private def far_node_000010011111000 : UniformFarTree := .leaf (farRanges far_node_000010011111000_ranges)

private theorem far_node_000010011111000_valid : far_node_000010011111000.Valid rect_000010011111000 := farRanges_valid rect_000010011111000 far_node_000010011111000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010011111001 : RayRectangle := (rect_00001001111100.half false true)

private def far_node_000010011111001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_56,power_57),(power_23,power_31),(power_37,power_54),(power_55,power_38),(power_64,power_25),(power_26,power_65)]

private def far_node_000010011111001 : UniformFarTree := .leaf (farRanges far_node_000010011111001_ranges)

private theorem far_node_000010011111001_valid : far_node_000010011111001.Valid rect_000010011111001 := farRanges_valid rect_000010011111001 far_node_000010011111001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001111100 : UniformFarTree := .split false far_node_000010011111000 far_node_000010011111001

private theorem far_node_00001001111100_valid : far_node_00001001111100.Valid rect_00001001111100 := ⟨far_node_000010011111000_valid, far_node_000010011111001_valid⟩

private def rect_00001001111101 : RayRectangle := (rect_0000100111110.half true true)

private def rect_000010011111010 : RayRectangle := (rect_00001001111101.half false false)

private def power_72 : FarPower := ⟨(333/256:ℚ), ⟨⟨(15170824938973/10000000000000:ℚ), (3792710224143/2500000000000:ℚ)⟩, ⟨333, 256, 0⟩, ⟨15170824938973, 10000000000000, 0⟩, ⟨3792710224143, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def power_73 : FarPower := ⟨(179/256:ℚ), ⟨⟨(2835876458081/5000000000000:ℚ), (2835880516697/5000000000000:ℚ)⟩, ⟨179, 128, -1⟩, ⟨2835876458081, 2500000000000, -1⟩, ⟨2835880516697, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_000010011111010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_56),(power_31,power_3),(power_44,power_72),(power_73,power_45),(power_25,power_46),(power_47,power_26)]

private def far_node_000010011111010 : UniformFarTree := .leaf (farRanges far_node_000010011111010_ranges)

private theorem far_node_000010011111010_valid : far_node_000010011111010.Valid rect_000010011111010 := farRanges_valid rect_000010011111010 far_node_000010011111010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010011111011 : RayRectangle := (rect_00001001111101.half false true)

private def power_74 : FarPower := ⟨(167/128:ℚ), ⟨⟨(15243095993709/10000000000000:ℚ), (1905389026269/1250000000000:ℚ)⟩, ⟨167, 128, 0⟩, ⟨15243095993709, 10000000000000, 0⟩, ⟨1905389026269, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_75 : FarPower := ⟨(89/128:ℚ), ⟨⟨(2810807116929/5000000000000:ℚ), (5621622405309/10000000000000:ℚ)⟩, ⟨89, 64, -1⟩, ⟨2810807116929, 2500000000000, -1⟩, ⟨5621622405309, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_000010011111011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_56,power_57),(power_31,power_3),(power_52,power_74),(power_75,power_53),(power_50,power_32),(power_35,power_51)]

private def far_node_000010011111011 : UniformFarTree := .leaf (farRanges far_node_000010011111011_ranges)

private theorem far_node_000010011111011_valid : far_node_000010011111011.Valid rect_000010011111011 := farRanges_valid rect_000010011111011 far_node_000010011111011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001111101 : UniformFarTree := .split false far_node_000010011111010 far_node_000010011111011

private theorem far_node_00001001111101_valid : far_node_00001001111101.Valid rect_00001001111101 := ⟨far_node_000010011111010_valid, far_node_000010011111011_valid⟩

private def far_node_0000100111110 : UniformFarTree := .split true far_node_00001001111100 far_node_00001001111101

private theorem far_node_0000100111110_valid : far_node_0000100111110.Valid rect_0000100111110 := ⟨far_node_00001001111100_valid, far_node_00001001111101_valid⟩

private def rect_0000100111111 : RayRectangle := (rect_000010011111.half false true)

private def rect_00001001111110 : RayRectangle := (rect_0000100111111.half true false)

private def rect_000010011111100 : RayRectangle := (rect_00001001111110.half false false)

private def far_node_000010011111100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_12),(power_23,power_31),(power_44,power_72),(power_73,power_45),(power_61,power_50),(power_51,power_62)]

private def far_node_000010011111100 : UniformFarTree := .leaf (farRanges far_node_000010011111100_ranges)

private theorem far_node_000010011111100_valid : far_node_000010011111100.Valid rect_000010011111100 := farRanges_valid rect_000010011111100 far_node_000010011111100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010011111101 : RayRectangle := (rect_00001001111110.half false true)

private def far_node_000010011111101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_12,power_13),(power_23,power_31),(power_52,power_74),(power_75,power_53),(power_66,power_24),(power_27,power_67)]

private def far_node_000010011111101 : UniformFarTree := .leaf (farRanges far_node_000010011111101_ranges)

private theorem far_node_000010011111101_valid : far_node_000010011111101.Valid rect_000010011111101 := farRanges_valid rect_000010011111101 far_node_000010011111101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001001111110 : UniformFarTree := .split false far_node_000010011111100 far_node_000010011111101

private theorem far_node_00001001111110_valid : far_node_00001001111110.Valid rect_00001001111110 := ⟨far_node_000010011111100_valid, far_node_000010011111101_valid⟩

private def rect_00001001111111 : RayRectangle := (rect_0000100111111.half true true)

private def power_76 : FarPower := ⟨(21/16:ℚ), ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩, by decide +kernel⟩

private def power_77 : FarPower := ⟨(11/16:ℚ), ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00001001111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_31,power_3),(power_54,power_76),(power_77,power_55),(power_64,power_48),(power_49,power_65)]

private def far_node_00001001111111 : UniformFarTree := .leaf (farRanges far_node_00001001111111_ranges)

private theorem far_node_00001001111111_valid : far_node_00001001111111.Valid rect_00001001111111 := farRanges_valid rect_00001001111111 far_node_00001001111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000100111111 : UniformFarTree := .split true far_node_00001001111110 far_node_00001001111111

private theorem far_node_0000100111111_valid : far_node_0000100111111.Valid rect_0000100111111 := ⟨far_node_00001001111110_valid, far_node_00001001111111_valid⟩

private def far_node_000010011111 : UniformFarTree := .split false far_node_0000100111110 far_node_0000100111111

private theorem far_node_000010011111_valid : far_node_000010011111.Valid rect_000010011111 := ⟨far_node_0000100111110_valid, far_node_0000100111111_valid⟩

private def far_node_00001001111 : UniformFarTree := .split true far_node_000010011110 far_node_000010011111

private theorem far_node_00001001111_valid : far_node_00001001111.Valid rect_00001001111 := ⟨far_node_000010011110_valid, far_node_000010011111_valid⟩

private def far_node_0000100111 : UniformFarTree := .split false far_node_00001001110 far_node_00001001111

private theorem far_node_0000100111_valid : far_node_0000100111.Valid rect_0000100111 := ⟨far_node_00001001110_valid, far_node_00001001111_valid⟩

private def far_node_000010011 : UniformFarTree := .split true far_node_0000100110 far_node_0000100111

private theorem far_node_000010011_valid : far_node_000010011.Valid rect_000010011 := ⟨far_node_0000100110_valid, far_node_0000100111_valid⟩

private def far_node_00001001 : UniformFarTree := .split false far_node_000010010 far_node_000010011

private theorem far_node_00001001_valid : far_node_00001001.Valid rect_00001001 := ⟨far_node_000010010_valid, far_node_000010011_valid⟩

private def far_node_0000100 : UniformFarTree := .split true far_node_00001000 far_node_00001001

private theorem far_node_0000100_valid : far_node_0000100.Valid rect_0000100 := ⟨far_node_00001000_valid, far_node_00001001_valid⟩

private def rect_0000101 : RayRectangle := (rect_000010.half false true)

private def rect_00001010 : RayRectangle := (rect_0000101.half true false)

private def rect_000010100 : RayRectangle := (rect_00001010.half false false)

private def rect_0000101000 : RayRectangle := (rect_000010100.half true false)

private def far_node_0000101000 : UniformFarTree := .excluded

private theorem far_node_0000101000_valid : far_node_0000101000.Valid rect_0000101000 := by decide +kernel

private def rect_0000101001 : RayRectangle := (rect_000010100.half true true)

private def rect_00001010010 : RayRectangle := (rect_0000101001.half false false)

private def far_node_00001010010 : UniformFarTree := .excluded

private theorem far_node_00001010010_valid : far_node_00001010010.Valid rect_00001010010 := by decide +kernel

private def rect_00001010011 : RayRectangle := (rect_0000101001.half false true)

private def rect_000010100110 : RayRectangle := (rect_00001010011.half true false)

private def far_node_000010100110 : UniformFarTree := .excluded

private theorem far_node_000010100110_valid : far_node_000010100110.Valid rect_000010100110 := by decide +kernel

private def rect_000010100111 : RayRectangle := (rect_00001010011.half true true)

private def rect_0000101001110 : RayRectangle := (rect_000010100111.half false false)

private def far_node_0000101001110 : UniformFarTree := .excluded

private theorem far_node_0000101001110_valid : far_node_0000101001110.Valid rect_0000101001110 := by decide +kernel

private def rect_0000101001111 : RayRectangle := (rect_000010100111.half false true)

private def rect_00001010011110 : RayRectangle := (rect_0000101001111.half true false)

private def far_node_00001010011110 : UniformFarTree := .excluded

private theorem far_node_00001010011110_valid : far_node_00001010011110.Valid rect_00001010011110 := by decide +kernel

private def rect_00001010011111 : RayRectangle := (rect_0000101001111.half true true)

private def rect_000010100111110 : RayRectangle := (rect_00001010011111.half false false)

private def far_node_000010100111110 : UniformFarTree := .excluded

private theorem far_node_000010100111110_valid : far_node_000010100111110.Valid rect_000010100111110 := by decide +kernel

private def rect_000010100111111 : RayRectangle := (rect_00001010011111.half false true)

private def power_78 : FarPower := ⟨(55/256:ℚ), ⟨⟨(34954134477/400000000000:ℚ), (436929368673/5000000000000:ℚ)⟩, ⟨55, 32, -3⟩, ⟨34954134477, 25000000000, -4⟩, ⟨436929368673, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_79 : FarPower := ⟨(7/32:ℚ), ⟨⟨(449584618043/5000000000000:ℚ), (224793675607/2500000000000:ℚ)⟩, ⟨7, 4, -3⟩, ⟨449584618043, 312500000000, -4⟩, ⟨224793675607, 156250000000, -4⟩⟩, by decide +kernel⟩

private def power_80 : FarPower := ⟨(7/128:ℚ), ⟨⟨(19981497049/2000000000000:ℚ), (99908646627/10000000000000:ℚ)⟩, ⟨7, 4, -5⟩, ⟨19981497049, 15625000000, -7⟩, ⟨99908646627, 78125000000, -7⟩⟩, by decide +kernel⟩

private def power_81 : FarPower := ⟨(1/16:ℚ), ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩, by decide +kernel⟩

private def power_82 : FarPower := ⟨(325/256:ℚ), ⟨⟨(7298618115709/5000000000000:ℚ), (14597250165817/10000000000000:ℚ)⟩, ⟨325, 256, 0⟩, ⟨7298618115709, 5000000000000, 0⟩, ⟨14597250165817, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_83 : FarPower := ⟨(187/256:ℚ), ⟨⟨(243149568397/400000000000:ℚ), (6078746846503/10000000000000:ℚ)⟩, ⟨187, 128, -1⟩, ⟨243149568397, 200000000000, -1⟩, ⟨6078746846503, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_84 : FarPower := ⟨(107/128:ℚ), ⟨⟨(7527457072153/10000000000000:ℚ), (3763731233941/5000000000000:ℚ)⟩, ⟨107, 64, -1⟩, ⟨7527457072153, 5000000000000, -1⟩, ⟨3763731233941, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_85 : FarPower := ⟨(217/256:ℚ), ⟨⟨(120240546987/156250000000:ℚ), (1539080018951/2000000000000:ℚ)⟩, ⟨217, 128, -1⟩, ⟨120240546987, 78125000000, -1⟩, ⟨1539080018951, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_86 : FarPower := ⟨(295/256:ℚ), ⟨⟨(12520021856233/10000000000000:ℚ), (1252002895749/1000000000000:ℚ)⟩, ⟨295, 256, 0⟩, ⟨12520021856233, 10000000000000, 0⟩, ⟨1252002895749, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def power_87 : FarPower := ⟨(149/128:ℚ), ⟨⟨(6361210964197/5000000000000:ℚ), (12722429659359/10000000000000:ℚ)⟩, ⟨149, 128, 0⟩, ⟨6361210964197, 5000000000000, 0⟩, ⟨12722429659359, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010100111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_78,power_79),(power_80,power_81),(power_82,power_5),(power_6,power_83),(power_84,power_85),(power_86,power_87)]

private def far_node_000010100111111 : UniformFarTree := .leaf (farRanges far_node_000010100111111_ranges)

private theorem far_node_000010100111111_valid : far_node_000010100111111.Valid rect_000010100111111 := farRanges_valid rect_000010100111111 far_node_000010100111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010011111 : UniformFarTree := .split false far_node_000010100111110 far_node_000010100111111

private theorem far_node_00001010011111_valid : far_node_00001010011111.Valid rect_00001010011111 := ⟨far_node_000010100111110_valid, far_node_000010100111111_valid⟩

private def far_node_0000101001111 : UniformFarTree := .split true far_node_00001010011110 far_node_00001010011111

private theorem far_node_0000101001111_valid : far_node_0000101001111.Valid rect_0000101001111 := ⟨far_node_00001010011110_valid, far_node_00001010011111_valid⟩

private def far_node_000010100111 : UniformFarTree := .split false far_node_0000101001110 far_node_0000101001111

private theorem far_node_000010100111_valid : far_node_000010100111.Valid rect_000010100111 := ⟨far_node_0000101001110_valid, far_node_0000101001111_valid⟩

private def far_node_00001010011 : UniformFarTree := .split true far_node_000010100110 far_node_000010100111

private theorem far_node_00001010011_valid : far_node_00001010011.Valid rect_00001010011 := ⟨far_node_000010100110_valid, far_node_000010100111_valid⟩

private def far_node_0000101001 : UniformFarTree := .split false far_node_00001010010 far_node_00001010011

private theorem far_node_0000101001_valid : far_node_0000101001.Valid rect_0000101001 := ⟨far_node_00001010010_valid, far_node_00001010011_valid⟩

private def far_node_000010100 : UniformFarTree := .split true far_node_0000101000 far_node_0000101001

private theorem far_node_000010100_valid : far_node_000010100.Valid rect_000010100 := ⟨far_node_0000101000_valid, far_node_0000101001_valid⟩

private def rect_000010101 : RayRectangle := (rect_00001010.half false true)

private def rect_0000101010 : RayRectangle := (rect_000010101.half true false)

private def rect_00001010100 : RayRectangle := (rect_0000101010.half false false)

private def far_node_00001010100 : UniformFarTree := .excluded

private theorem far_node_00001010100_valid : far_node_00001010100.Valid rect_00001010100 := by decide +kernel

private def rect_00001010101 : RayRectangle := (rect_0000101010.half false true)

private def rect_000010101010 : RayRectangle := (rect_00001010101.half true false)

private def far_node_000010101010 : UniformFarTree := .excluded

private theorem far_node_000010101010_valid : far_node_000010101010.Valid rect_000010101010 := by decide +kernel

private def rect_000010101011 : RayRectangle := (rect_00001010101.half true true)

private def rect_0000101010110 : RayRectangle := (rect_000010101011.half false false)

private def far_node_0000101010110 : UniformFarTree := .excluded

private theorem far_node_0000101010110_valid : far_node_0000101010110.Valid rect_0000101010110 := by decide +kernel

private def rect_0000101010111 : RayRectangle := (rect_000010101011.half false true)

private def rect_00001010101110 : RayRectangle := (rect_0000101010111.half true false)

private def far_node_00001010101110 : UniformFarTree := .excluded

private theorem far_node_00001010101110_valid : far_node_00001010101110.Valid rect_00001010101110 := by decide +kernel

private def rect_00001010101111 : RayRectangle := (rect_0000101010111.half true true)

private def rect_000010101011110 : RayRectangle := (rect_00001010101111.half false false)

private def far_node_000010101011110 : UniformFarTree := .excluded

private theorem far_node_000010101011110_valid : far_node_000010101011110.Valid rect_000010101011110 := by decide +kernel

private def rect_000010101011111 : RayRectangle := (rect_00001010101111.half false true)

private def power_88 : FarPower := ⟨(63/256:ℚ), ⟨⟨(1083718148241/10000000000000:ℚ), (541862112969/5000000000000:ℚ)⟩, ⟨63, 32, -3⟩, ⟨1083718148241, 625000000000, -4⟩, ⟨541862112969, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_89 : FarPower := ⟨(1/4:ℚ), ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩, by decide +kernel⟩

private def power_90 : FarPower := ⟨(3/128:ℚ), ⟨⟨(1304181617/500000000000:ℚ), (26084023957/10000000000000:ℚ)⟩, ⟨3, 2, -6⟩, ⟨1304181617, 976562500, -9⟩, ⟨26084023957, 19531250000, -9⟩⟩, by decide +kernel⟩

private def power_91 : FarPower := ⟨(1/32:ℚ), ⟨⟨(20576024771/5000000000000:ℚ), (20576310019/5000000000000:ℚ)⟩, ⟨1, 1, -5⟩, ⟨20576024771, 19531250000, -8⟩, ⟨20576310019, 19531250000, -8⟩⟩, by decide +kernel⟩

private def power_92 : FarPower := ⟨(99/128:ℚ), ⟨⟨(1663788073811/2500000000000:ℚ), (3327579567181/5000000000000:ℚ)⟩, ⟨99, 64, -1⟩, ⟨1663788073811, 1250000000000, -1⟩, ⟨3327579567181, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_93 : FarPower := ⟨(201/256:ℚ), ⟨⟨(6815679932597/10000000000000:ℚ), (3407843263353/5000000000000:ℚ)⟩, ⟨201, 128, -1⟩, ⟨6815679932597, 5000000000000, -1⟩, ⟨3407843263353, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_94 : FarPower := ⟨(311/256:ℚ), ⟨⟨(6806619837307/5000000000000:ℚ), (1361325027201/1000000000000:ℚ)⟩, ⟨311, 256, 0⟩, ⟨6806619837307, 5000000000000, 0⟩, ⟨1361325027201, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def power_95 : FarPower := ⟨(157/128:ℚ), ⟨⟨(6910979487267/5000000000000:ℚ), (13821970265177/10000000000000:ℚ)⟩, ⟨157, 128, 0⟩, ⟨6910979487267, 5000000000000, 0⟩, ⟨13821970265177, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_88,power_89),(power_90,power_91),(power_82,power_5),(power_6,power_83),(power_92,power_93),(power_94,power_95)]

private def far_node_000010101011111 : UniformFarTree := .leaf (farRanges far_node_000010101011111_ranges)

private theorem far_node_000010101011111_valid : far_node_000010101011111.Valid rect_000010101011111 := farRanges_valid rect_000010101011111 far_node_000010101011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010101111 : UniformFarTree := .split false far_node_000010101011110 far_node_000010101011111

private theorem far_node_00001010101111_valid : far_node_00001010101111.Valid rect_00001010101111 := ⟨far_node_000010101011110_valid, far_node_000010101011111_valid⟩

private def far_node_0000101010111 : UniformFarTree := .split true far_node_00001010101110 far_node_00001010101111

private theorem far_node_0000101010111_valid : far_node_0000101010111.Valid rect_0000101010111 := ⟨far_node_00001010101110_valid, far_node_00001010101111_valid⟩

private def far_node_000010101011 : UniformFarTree := .split false far_node_0000101010110 far_node_0000101010111

private theorem far_node_000010101011_valid : far_node_000010101011.Valid rect_000010101011 := ⟨far_node_0000101010110_valid, far_node_0000101010111_valid⟩

private def far_node_00001010101 : UniformFarTree := .split true far_node_000010101010 far_node_000010101011

private theorem far_node_00001010101_valid : far_node_00001010101.Valid rect_00001010101 := ⟨far_node_000010101010_valid, far_node_000010101011_valid⟩

private def far_node_0000101010 : UniformFarTree := .split false far_node_00001010100 far_node_00001010101

private theorem far_node_0000101010_valid : far_node_0000101010.Valid rect_0000101010 := ⟨far_node_00001010100_valid, far_node_00001010101_valid⟩

private def rect_0000101011 : RayRectangle := (rect_000010101.half true true)

private def rect_00001010110 : RayRectangle := (rect_0000101011.half false false)

private def rect_000010101100 : RayRectangle := (rect_00001010110.half true false)

private def rect_0000101011000 : RayRectangle := (rect_000010101100.half false false)

private def far_node_0000101011000 : UniformFarTree := .excluded

private theorem far_node_0000101011000_valid : far_node_0000101011000.Valid rect_0000101011000 := by decide +kernel

private def rect_0000101011001 : RayRectangle := (rect_000010101100.half false true)

private def rect_00001010110010 : RayRectangle := (rect_0000101011001.half true false)

private def far_node_00001010110010 : UniformFarTree := .excluded

private theorem far_node_00001010110010_valid : far_node_00001010110010.Valid rect_00001010110010 := by decide +kernel

private def rect_00001010110011 : RayRectangle := (rect_0000101011001.half true true)

private def rect_000010101100110 : RayRectangle := (rect_00001010110011.half false false)

private def far_node_000010101100110 : UniformFarTree := .excluded

private theorem far_node_000010101100110_valid : far_node_000010101100110.Valid rect_000010101100110 := by decide +kernel

private def rect_000010101100111 : RayRectangle := (rect_00001010110011.half false true)

private def power_96 : FarPower := ⟨(59/256:ℚ), ⟨⟨(976704164317/10000000000000:ℚ), (488354949069/5000000000000:ℚ)⟩, ⟨59, 32, -3⟩, ⟨976704164317, 625000000000, -4⟩, ⟨488354949069, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_97 : FarPower := ⟨(15/64:ℚ), ⟨⟨(1003071913283/10000000000000:ℚ), (501538867231/5000000000000:ℚ)⟩, ⟨15, 8, -3⟩, ⟨1003071913283, 625000000000, -4⟩, ⟨501538867231, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_98 : FarPower := ⟨(5/128:ℚ), ⟨⟨(58612514287/10000000000000:ℚ), (58613274521/10000000000000:ℚ)⟩, ⟨5, 4, -5⟩, ⟨58612514287, 39062500000, -8⟩, ⟨58613274521, 39062500000, -8⟩⟩, by decide +kernel⟩

private def power_99 : FarPower := ⟨(3/64:ℚ), ⟨⟨(39125489171/5000000000000:ℚ), (19562984057/2500000000000:ℚ)⟩, ⟨3, 2, -5⟩, ⟨39125489171, 39062500000, -7⟩, ⟨19562984057, 19531250000, -7⟩⟩, by decide +kernel⟩

private def power_100 : FarPower := ⟨(103/128:ℚ), ⟨⟨(1771587491989/2500000000000:ℚ), (7086356127453/10000000000000:ℚ)⟩, ⟨103, 64, -1⟩, ⟨1771587491989, 1250000000000, -1⟩, ⟨7086356127453, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_101 : FarPower := ⟨(209/256:ℚ), ⟨⟨(3625306203437/5000000000000:ℚ), (7250618289829/10000000000000:ℚ)⟩, ⟨209, 128, -1⟩, ⟨3625306203437, 2500000000000, -1⟩, ⟨7250618289829, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_102 : FarPower := ⟨(303/256:ℚ), ⟨⟨(13062409454809/10000000000000:ℚ), (13062418261771/10000000000000:ℚ)⟩, ⟨303, 256, 0⟩, ⟨13062409454809, 10000000000000, 0⟩, ⟨13062418261771, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_103 : FarPower := ⟨(153/128:ℚ), ⟨⟨(6633993184877/5000000000000:ℚ), (6633997919101/5000000000000:ℚ)⟩, ⟨153, 128, 0⟩, ⟨6633993184877, 5000000000000, 0⟩, ⟨6633997919101, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_96,power_97),(power_98,power_99),(power_82,power_5),(power_6,power_83),(power_100,power_101),(power_102,power_103)]

private def far_node_000010101100111 : UniformFarTree := .leaf (farRanges far_node_000010101100111_ranges)

private theorem far_node_000010101100111_valid : far_node_000010101100111.Valid rect_000010101100111 := farRanges_valid rect_000010101100111 far_node_000010101100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010110011 : UniformFarTree := .split false far_node_000010101100110 far_node_000010101100111

private theorem far_node_00001010110011_valid : far_node_00001010110011.Valid rect_00001010110011 := ⟨far_node_000010101100110_valid, far_node_000010101100111_valid⟩

private def far_node_0000101011001 : UniformFarTree := .split true far_node_00001010110010 far_node_00001010110011

private theorem far_node_0000101011001_valid : far_node_0000101011001.Valid rect_0000101011001 := ⟨far_node_00001010110010_valid, far_node_00001010110011_valid⟩

private def far_node_000010101100 : UniformFarTree := .split false far_node_0000101011000 far_node_0000101011001

private theorem far_node_000010101100_valid : far_node_000010101100.Valid rect_000010101100 := ⟨far_node_0000101011000_valid, far_node_0000101011001_valid⟩

private def rect_000010101101 : RayRectangle := (rect_00001010110.half true true)

private def rect_0000101011010 : RayRectangle := (rect_000010101101.half false false)

private def rect_00001010110100 : RayRectangle := (rect_0000101011010.half true false)

private def rect_000010101101000 : RayRectangle := (rect_00001010110100.half false false)

private def far_node_000010101101000 : UniformFarTree := .excluded

private theorem far_node_000010101101000_valid : far_node_000010101101000.Valid rect_000010101101000 := by decide +kernel

private def rect_000010101101001 : RayRectangle := (rect_00001010110100.half false true)

private def power_104 : FarPower := ⟨(57/256:ℚ), ⟨⟨(924750950479/10000000000000:ℚ), (924756506869/10000000000000:ℚ)⟩, ⟨57, 32, -3⟩, ⟨924750950479, 625000000000, -4⟩, ⟨924756506869, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_105 : FarPower := ⟨(29/128:ℚ), ⟨⟨(475298279631/5000000000000:ℚ), (59412637801/625000000000:ℚ)⟩, ⟨29, 16, -3⟩, ⟨475298279631, 312500000000, -4⟩, ⟨59412637801, 39062500000, -4⟩⟩, by decide +kernel⟩

private def power_106 : FarPower := ⟨(105/128:ℚ), ⟨⟨(7305674757451/10000000000000:ℚ), (3652840272797/5000000000000:ℚ)⟩, ⟨105, 64, -1⟩, ⟨7305674757451, 5000000000000, -1⟩, ⟨3652840272797, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_107 : FarPower := ⟨(213/256:ℚ), ⟨⟨(7471782157663/10000000000000:ℚ), (7471787653471/10000000000000:ℚ)⟩, ⟨213, 128, -1⟩, ⟨7471782157663, 5000000000000, -1⟩, ⟨7471787653471, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_108 : FarPower := ⟨(299/256:ℚ), ⟨⟨(6395077258987/5000000000000:ℚ), (12790162461491/10000000000000:ℚ)⟩, ⟨299, 256, 0⟩, ⟨6395077258987, 5000000000000, 0⟩, ⟨12790162461491, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_109 : FarPower := ⟨(151/128:ℚ), ⟨⟨(12994147399467/10000000000000:ℚ), (6497077994291/5000000000000:ℚ)⟩, ⟨151, 128, 0⟩, ⟨12994147399467, 10000000000000, 0⟩, ⟨6497077994291, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_104,power_105),(power_99,power_80),(power_82,power_5),(power_6,power_83),(power_106,power_107),(power_108,power_109)]

private def far_node_000010101101001 : UniformFarTree := .leaf (farRanges far_node_000010101101001_ranges)

private theorem far_node_000010101101001_valid : far_node_000010101101001.Valid rect_000010101101001 := farRanges_valid rect_000010101101001 far_node_000010101101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010110100 : UniformFarTree := .split false far_node_000010101101000 far_node_000010101101001

private theorem far_node_00001010110100_valid : far_node_00001010110100.Valid rect_00001010110100 := ⟨far_node_000010101101000_valid, far_node_000010101101001_valid⟩

private def rect_00001010110101 : RayRectangle := (rect_0000101011010.half true true)

private def rect_000010101101010 : RayRectangle := (rect_00001010110101.half false false)

private def power_110 : FarPower := ⟨(27/32:ℚ), ⟨⟨(1909815947631/2500000000000:ℚ), (7639268982143/10000000000000:ℚ)⟩, ⟨27, 16, -1⟩, ⟨1909815947631, 1250000000000, -1⟩, ⟨7639268982143, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_111 : FarPower := ⟨(37/32:ℚ), ⟨⟨(12587355411647/10000000000000:ℚ), (6293681360741/5000000000000:ℚ)⟩, ⟨37, 32, 0⟩, ⟨12587355411647, 10000000000000, 0⟩, ⟨6293681360741, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101101010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_104),(power_80,power_81),(power_4,power_37),(power_38,power_7),(power_107,power_110),(power_111,power_108)]

private def far_node_000010101101010 : UniformFarTree := .leaf (farRanges far_node_000010101101010_ranges)

private theorem far_node_000010101101010_valid : far_node_000010101101010.Valid rect_000010101101010 := farRanges_valid rect_000010101101010 far_node_000010101101010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010101101011 : RayRectangle := (rect_00001010110101.half false true)

private def power_112 : FarPower := ⟨(53/64:ℚ), ⟨⟨(1854064983593/2500000000000:ℚ), (3708132764471/5000000000000:ℚ)⟩, ⟨53, 32, -1⟩, ⟨1854064983593, 1250000000000, -1⟩, ⟨3708132764471, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_113 : FarPower := ⟨(215/256:ℚ), ⟨⟨(3791642190651/5000000000000:ℚ), (1516657935127/2000000000000:ℚ)⟩, ⟨215, 128, -1⟩, ⟨3791642190651, 2500000000000, -1⟩, ⟨1516657935127, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_114 : FarPower := ⟨(297/256:ℚ), ⟨⟨(12654822164473/10000000000000:ℚ), (12654829684211/10000000000000:ℚ)⟩, ⟨297, 256, 0⟩, ⟨12654822164473, 10000000000000, 0⟩, ⟨12654829684211, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_115 : FarPower := ⟨(75/64:ℚ), ⟨⟨(12858019748659/10000000000000:ℚ), (12858027906051/10000000000000:ℚ)⟩, ⟨75, 64, 0⟩, ⟨12858019748659, 10000000000000, 0⟩, ⟨12858027906051, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_104,power_105),(power_80,power_81),(power_36,power_44),(power_45,power_39),(power_112,power_113),(power_114,power_115)]

private def far_node_000010101101011 : UniformFarTree := .leaf (farRanges far_node_000010101101011_ranges)

private theorem far_node_000010101101011_valid : far_node_000010101101011.Valid rect_000010101101011 := farRanges_valid rect_000010101101011 far_node_000010101101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010110101 : UniformFarTree := .split false far_node_000010101101010 far_node_000010101101011

private theorem far_node_00001010110101_valid : far_node_00001010110101.Valid rect_00001010110101 := ⟨far_node_000010101101010_valid, far_node_000010101101011_valid⟩

private def far_node_0000101011010 : UniformFarTree := .split true far_node_00001010110100 far_node_00001010110101

private theorem far_node_0000101011010_valid : far_node_0000101011010.Valid rect_0000101011010 := ⟨far_node_00001010110100_valid, far_node_00001010110101_valid⟩

private def rect_0000101011011 : RayRectangle := (rect_000010101101.half false true)

private def rect_00001010110110 : RayRectangle := (rect_0000101011011.half true false)

private def rect_000010101101100 : RayRectangle := (rect_00001010110110.half false false)

private def far_node_000010101101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_96),(power_99,power_80),(power_4,power_37),(power_38,power_7),(power_101,power_112),(power_115,power_102)]

private def far_node_000010101101100 : UniformFarTree := .leaf (farRanges far_node_000010101101100_ranges)

private theorem far_node_000010101101100_valid : far_node_000010101101100.Valid rect_000010101101100 := farRanges_valid rect_000010101101100 far_node_000010101101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010101101101 : RayRectangle := (rect_00001010110110.half false true)

private def power_116 : FarPower := ⟨(13/16:ℚ), ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩, by decide +kernel⟩

private def power_117 : FarPower := ⟨(211/256:ℚ), ⟨⟨(1840222675199/2500000000000:ℚ), (7360896392811/10000000000000:ℚ)⟩, ⟨211, 128, -1⟩, ⟨1840222675199, 1250000000000, -1⟩, ⟨7360896392811, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_118 : FarPower := ⟨(301/256:ℚ), ⟨⟨(12926017436763/10000000000000:ℚ), (6463012904677/5000000000000:ℚ)⟩, ⟨301, 256, 0⟩, ⟨12926017436763, 10000000000000, 0⟩, ⟨6463012904677, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_119 : FarPower := ⟨(19/16:ℚ), ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_96,power_97),(power_99,power_80),(power_36,power_44),(power_45,power_39),(power_116,power_117),(power_118,power_119)]

private def far_node_000010101101101 : UniformFarTree := .leaf (farRanges far_node_000010101101101_ranges)

private theorem far_node_000010101101101_valid : far_node_000010101101101.Valid rect_000010101101101 := farRanges_valid rect_000010101101101 far_node_000010101101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010110110 : UniformFarTree := .split false far_node_000010101101100 far_node_000010101101101

private theorem far_node_00001010110110_valid : far_node_00001010110110.Valid rect_00001010110110 := ⟨far_node_000010101101100_valid, far_node_000010101101101_valid⟩

private def rect_00001010110111 : RayRectangle := (rect_0000101011011.half true true)

private def rect_000010101101110 : RayRectangle := (rect_00001010110111.half false false)

private def far_node_000010101101110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_96),(power_80,power_81),(power_5,power_52),(power_53,power_6),(power_117,power_84),(power_87,power_118)]

private def far_node_000010101101110 : UniformFarTree := .leaf (farRanges far_node_000010101101110_ranges)

private theorem far_node_000010101101110_valid : far_node_000010101101110.Valid rect_000010101101110 := farRanges_valid rect_000010101101110 far_node_000010101101110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010101101111 : RayRectangle := (rect_00001010110111.half false true)

private def far_node_000010101101111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_96,power_97),(power_80,power_81),(power_37,power_54),(power_55,power_38),(power_106,power_107),(power_108,power_109)]

private def far_node_000010101101111 : UniformFarTree := .leaf (farRanges far_node_000010101101111_ranges)

private theorem far_node_000010101101111_valid : far_node_000010101101111.Valid rect_000010101101111 := farRanges_valid rect_000010101101111 far_node_000010101101111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010110111 : UniformFarTree := .split false far_node_000010101101110 far_node_000010101101111

private theorem far_node_00001010110111_valid : far_node_00001010110111.Valid rect_00001010110111 := ⟨far_node_000010101101110_valid, far_node_000010101101111_valid⟩

private def far_node_0000101011011 : UniformFarTree := .split true far_node_00001010110110 far_node_00001010110111

private theorem far_node_0000101011011_valid : far_node_0000101011011.Valid rect_0000101011011 := ⟨far_node_00001010110110_valid, far_node_00001010110111_valid⟩

private def far_node_000010101101 : UniformFarTree := .split false far_node_0000101011010 far_node_0000101011011

private theorem far_node_000010101101_valid : far_node_000010101101.Valid rect_000010101101 := ⟨far_node_0000101011010_valid, far_node_0000101011011_valid⟩

private def far_node_00001010110 : UniformFarTree := .split true far_node_000010101100 far_node_000010101101

private theorem far_node_00001010110_valid : far_node_00001010110.Valid rect_00001010110 := ⟨far_node_000010101100_valid, far_node_000010101101_valid⟩

private def rect_00001010111 : RayRectangle := (rect_0000101011.half false true)

private def rect_000010101110 : RayRectangle := (rect_00001010111.half true false)

private def rect_0000101011100 : RayRectangle := (rect_000010101110.half false false)

private def rect_00001010111000 : RayRectangle := (rect_0000101011100.half true false)

private def rect_000010101110000 : RayRectangle := (rect_00001010111000.half false false)

private def far_node_000010101110000 : UniformFarTree := .excluded

private theorem far_node_000010101110000_valid : far_node_000010101110000.Valid rect_000010101110000 := by decide +kernel

private def rect_000010101110001 : RayRectangle := (rect_00001010111000.half false true)

private def power_120 : FarPower := ⟨(61/256:ℚ), ⟨⟨(128712249713/1250000000000:ℚ), (1029703905323/10000000000000:ℚ)⟩, ⟨61, 32, -3⟩, ⟨128712249713, 78125000000, -4⟩, ⟨1029703905323, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_121 : FarPower := ⟨(31/128:ℚ), ⟨⟨(528290325643/5000000000000:ℚ), (1056586644413/10000000000000:ℚ)⟩, ⟨31, 16, -3⟩, ⟨528290325643, 312500000000, -4⟩, ⟨1056586644413, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_122 : FarPower := ⟨(101/128:ℚ), ⟨⟨(686950239913/1000000000000:ℚ), (429344306809/625000000000:ℚ)⟩, ⟨101, 64, -1⟩, ⟨686950239913, 500000000000, -1⟩, ⟨429344306809, 312500000000, -1⟩⟩, by decide +kernel⟩

private def power_123 : FarPower := ⟨(205/256:ℚ), ⟨⟨(7031905055097/10000000000000:ℚ), (1406382260829/2000000000000:ℚ)⟩, ⟨205, 128, -1⟩, ⟨7031905055097, 5000000000000, -1⟩, ⟨1406382260829, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_124 : FarPower := ⟨(307/256:ℚ), ⟨⟨(13336774992933/10000000000000:ℚ), (13336784684523/10000000000000:ℚ)⟩, ⟨307, 256, 0⟩, ⟨13336774992933, 10000000000000, 0⟩, ⟨13336784684523, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_125 : FarPower := ⟨(155/128:ℚ), ⟨⟨(3385981832037/2500000000000:ℚ), (13543937697107/10000000000000:ℚ)⟩, ⟨155, 128, 0⟩, ⟨3385981832037, 2500000000000, 0⟩, ⟨13543937697107, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_120,power_121),(power_91,power_98),(power_82,power_5),(power_6,power_83),(power_122,power_123),(power_124,power_125)]

private def far_node_000010101110001 : UniformFarTree := .leaf (farRanges far_node_000010101110001_ranges)

private theorem far_node_000010101110001_valid : far_node_000010101110001.Valid rect_000010101110001 := farRanges_valid rect_000010101110001 far_node_000010101110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010111000 : UniformFarTree := .split false far_node_000010101110000 far_node_000010101110001

private theorem far_node_00001010111000_valid : far_node_00001010111000.Valid rect_00001010111000 := ⟨far_node_000010101110000_valid, far_node_000010101110001_valid⟩

private def rect_00001010111001 : RayRectangle := (rect_0000101011100.half true true)

private def rect_000010101110010 : RayRectangle := (rect_00001010111001.half false false)

private def far_node_000010101110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_120),(power_98,power_99),(power_4,power_37),(power_38,power_7),(power_123,power_116),(power_119,power_124)]

private def far_node_000010101110010 : UniformFarTree := .leaf (farRanges far_node_000010101110010_ranges)

private theorem far_node_000010101110010_valid : far_node_000010101110010.Valid rect_000010101110010 := farRanges_valid rect_000010101110010 far_node_000010101110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010101110011 : RayRectangle := (rect_00001010111001.half false true)

private def power_126 : FarPower := ⟨(51/64:ℚ), ⟨⟨(3488807639429/5000000000000:ℚ), (3488810808071/5000000000000:ℚ)⟩, ⟨51, 32, -1⟩, ⟨3488807639429, 2500000000000, -1⟩, ⟨3488810808071, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_127 : FarPower := ⟨(207/256:ℚ), ⟨⟨(7140949704427/10000000000000:ℚ), (7140955773059/10000000000000:ℚ)⟩, ⟨207, 128, -1⟩, ⟨7140949704427, 5000000000000, -1⟩, ⟨7140955773059, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_128 : FarPower := ⟨(305/256:ℚ), ⟨⟨(6599664559901/5000000000000:ℚ), (13199338366431/10000000000000:ℚ)⟩, ⟨305, 256, 0⟩, ⟨6599664559901, 5000000000000, 0⟩, ⟨13199338366431, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_129 : FarPower := ⟨(77/64:ℚ), ⟨⟨(6702847405781/5000000000000:ℚ), (13405704727619/10000000000000:ℚ)⟩, ⟨77, 64, 0⟩, ⟨6702847405781, 5000000000000, 0⟩, ⟨13405704727619, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_120,power_121),(power_98,power_99),(power_36,power_44),(power_45,power_39),(power_126,power_127),(power_128,power_129)]

private def far_node_000010101110011 : UniformFarTree := .leaf (farRanges far_node_000010101110011_ranges)

private theorem far_node_000010101110011_valid : far_node_000010101110011.Valid rect_000010101110011 := farRanges_valid rect_000010101110011 far_node_000010101110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010111001 : UniformFarTree := .split false far_node_000010101110010 far_node_000010101110011

private theorem far_node_00001010111001_valid : far_node_00001010111001.Valid rect_00001010111001 := ⟨far_node_000010101110010_valid, far_node_000010101110011_valid⟩

private def far_node_0000101011100 : UniformFarTree := .split true far_node_00001010111000 far_node_00001010111001

private theorem far_node_0000101011100_valid : far_node_0000101011100.Valid rect_0000101011100 := ⟨far_node_00001010111000_valid, far_node_00001010111001_valid⟩

private def rect_0000101011101 : RayRectangle := (rect_000010101110.half false true)

private def rect_00001010111010 : RayRectangle := (rect_0000101011101.half true false)

private def rect_000010101110100 : RayRectangle := (rect_00001010111010.half false false)

private def far_node_000010101110100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_88),(power_91,power_98),(power_4,power_37),(power_38,power_7),(power_93,power_126),(power_129,power_94)]

private def far_node_000010101110100 : UniformFarTree := .leaf (farRanges far_node_000010101110100_ranges)

private theorem far_node_000010101110100_valid : far_node_000010101110100.Valid rect_000010101110100 := farRanges_valid rect_000010101110100 far_node_000010101110100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010101110101 : RayRectangle := (rect_00001010111010.half false true)

private def power_130 : FarPower := ⟨(25/32:ℚ), ⟨⟨(6762013876649/10000000000000:ℚ), (338101027687/500000000000:ℚ)⟩, ⟨25, 16, -1⟩, ⟨6762013876649, 5000000000000, -1⟩, ⟨338101027687, 250000000000, -1⟩⟩, by decide +kernel⟩

private def power_131 : FarPower := ⟨(203/256:ℚ), ⟨⟨(6923480954413/10000000000000:ℚ), (6923487378619/10000000000000:ℚ)⟩, ⟨203, 128, -1⟩, ⟨6923480954413, 5000000000000, -1⟩, ⟨6923487378619, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_132 : FarPower := ⟨(309/256:ℚ), ⟨⟨(13474745648683/10000000000000:ℚ), (13474755790529/10000000000000:ℚ)⟩, ⟨309, 256, 0⟩, ⟨13474745648683, 10000000000000, 0⟩, ⟨13474755790529, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_133 : FarPower := ⟨(39/32:ℚ), ⟨⟨(6841341256769/5000000000000:ℚ), (3420673335173/2500000000000:ℚ)⟩, ⟨39, 32, 0⟩, ⟨6841341256769, 5000000000000, 0⟩, ⟨3420673335173, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010101110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_88,power_89),(power_91,power_98),(power_36,power_44),(power_45,power_39),(power_130,power_131),(power_132,power_133)]

private def far_node_000010101110101 : UniformFarTree := .leaf (farRanges far_node_000010101110101_ranges)

private theorem far_node_000010101110101_valid : far_node_000010101110101.Valid rect_000010101110101 := farRanges_valid rect_000010101110101 far_node_000010101110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010111010 : UniformFarTree := .split false far_node_000010101110100 far_node_000010101110101

private theorem far_node_00001010111010_valid : far_node_00001010111010.Valid rect_00001010111010 := ⟨far_node_000010101110100_valid, far_node_000010101110101_valid⟩

private def rect_00001010111011 : RayRectangle := (rect_0000101011101.half true true)

private def far_node_00001010111011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_98,power_99),(power_5,power_54),(power_55,power_6),(power_122,power_100),(power_103,power_125)]

private def far_node_00001010111011 : UniformFarTree := .leaf (farRanges far_node_00001010111011_ranges)

private theorem far_node_00001010111011_valid : far_node_00001010111011.Valid rect_00001010111011 := farRanges_valid rect_00001010111011 far_node_00001010111011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101011101 : UniformFarTree := .split true far_node_00001010111010 far_node_00001010111011

private theorem far_node_0000101011101_valid : far_node_0000101011101.Valid rect_0000101011101 := ⟨far_node_00001010111010_valid, far_node_00001010111011_valid⟩

private def far_node_000010101110 : UniformFarTree := .split false far_node_0000101011100 far_node_0000101011101

private theorem far_node_000010101110_valid : far_node_000010101110.Valid rect_000010101110 := ⟨far_node_0000101011100_valid, far_node_0000101011101_valid⟩

private def rect_000010101111 : RayRectangle := (rect_00001010111.half true true)

private def rect_0000101011110 : RayRectangle := (rect_000010101111.half false false)

private def rect_00001010111100 : RayRectangle := (rect_0000101011110.half true false)

private def rect_000010101111000 : RayRectangle := (rect_00001010111100.half false false)

private def far_node_000010101111000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_120),(power_99,power_80),(power_5,power_52),(power_53,power_6),(power_127,power_106),(power_109,power_128)]

private def far_node_000010101111000 : UniformFarTree := .leaf (farRanges far_node_000010101111000_ranges)

private theorem far_node_000010101111000_valid : far_node_000010101111000.Valid rect_000010101111000 := farRanges_valid rect_000010101111000 far_node_000010101111000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010101111001 : RayRectangle := (rect_00001010111100.half false true)

private def far_node_000010101111001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_120,power_121),(power_99,power_80),(power_37,power_54),(power_55,power_38),(power_100,power_101),(power_102,power_103)]

private def far_node_000010101111001 : UniformFarTree := .leaf (farRanges far_node_000010101111001_ranges)

private theorem far_node_000010101111001_valid : far_node_000010101111001.Valid rect_000010101111001 := farRanges_valid rect_000010101111001 far_node_000010101111001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001010111100 : UniformFarTree := .split false far_node_000010101111000 far_node_000010101111001

private theorem far_node_00001010111100_valid : far_node_00001010111100.Valid rect_00001010111100 := ⟨far_node_000010101111000_valid, far_node_000010101111001_valid⟩

private def rect_00001010111101 : RayRectangle := (rect_0000101011110.half true true)

private def far_node_00001010111101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_80,power_81),(power_44,power_74),(power_75,power_45),(power_116,power_112),(power_115,power_119)]

private def far_node_00001010111101 : UniformFarTree := .leaf (farRanges far_node_00001010111101_ranges)

private theorem far_node_00001010111101_valid : far_node_00001010111101.Valid rect_00001010111101 := farRanges_valid rect_00001010111101 far_node_00001010111101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101011110 : UniformFarTree := .split true far_node_00001010111100 far_node_00001010111101

private theorem far_node_0000101011110_valid : far_node_0000101011110.Valid rect_0000101011110 := ⟨far_node_00001010111100_valid, far_node_00001010111101_valid⟩

private def rect_0000101011111 : RayRectangle := (rect_000010101111.half false true)

private def rect_00001010111110 : RayRectangle := (rect_0000101011111.half true false)

private def far_node_00001010111110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_99,power_80),(power_44,power_74),(power_75,power_45),(power_126,power_116),(power_119,power_129)]

private def far_node_00001010111110 : UniformFarTree := .leaf (farRanges far_node_00001010111110_ranges)

private theorem far_node_00001010111110_valid : far_node_00001010111110.Valid rect_00001010111110 := farRanges_valid rect_00001010111110 far_node_00001010111110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001010111111 : RayRectangle := (rect_0000101011111.half true true)

private def far_node_00001010111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_80,power_81),(power_54,power_76),(power_77,power_55),(power_100,power_106),(power_109,power_103)]

private def far_node_00001010111111 : UniformFarTree := .leaf (farRanges far_node_00001010111111_ranges)

private theorem far_node_00001010111111_valid : far_node_00001010111111.Valid rect_00001010111111 := farRanges_valid rect_00001010111111 far_node_00001010111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101011111 : UniformFarTree := .split true far_node_00001010111110 far_node_00001010111111

private theorem far_node_0000101011111_valid : far_node_0000101011111.Valid rect_0000101011111 := ⟨far_node_00001010111110_valid, far_node_00001010111111_valid⟩

private def far_node_000010101111 : UniformFarTree := .split false far_node_0000101011110 far_node_0000101011111

private theorem far_node_000010101111_valid : far_node_000010101111.Valid rect_000010101111 := ⟨far_node_0000101011110_valid, far_node_0000101011111_valid⟩

private def far_node_00001010111 : UniformFarTree := .split true far_node_000010101110 far_node_000010101111

private theorem far_node_00001010111_valid : far_node_00001010111.Valid rect_00001010111 := ⟨far_node_000010101110_valid, far_node_000010101111_valid⟩

private def far_node_0000101011 : UniformFarTree := .split false far_node_00001010110 far_node_00001010111

private theorem far_node_0000101011_valid : far_node_0000101011.Valid rect_0000101011 := ⟨far_node_00001010110_valid, far_node_00001010111_valid⟩

private def far_node_000010101 : UniformFarTree := .split true far_node_0000101010 far_node_0000101011

private theorem far_node_000010101_valid : far_node_000010101.Valid rect_000010101 := ⟨far_node_0000101010_valid, far_node_0000101011_valid⟩

private def far_node_00001010 : UniformFarTree := .split false far_node_000010100 far_node_000010101

private theorem far_node_00001010_valid : far_node_00001010.Valid rect_00001010 := ⟨far_node_000010100_valid, far_node_000010101_valid⟩

private def rect_00001011 : RayRectangle := (rect_0000101.half true true)

private def rect_000010110 : RayRectangle := (rect_00001011.half false false)

private def rect_0000101100 : RayRectangle := (rect_000010110.half true false)

private def rect_00001011000 : RayRectangle := (rect_0000101100.half false false)

private def rect_000010110000 : RayRectangle := (rect_00001011000.half true false)

private def rect_0000101100000 : RayRectangle := (rect_000010110000.half false false)

private def far_node_0000101100000 : UniformFarTree := .excluded

private theorem far_node_0000101100000_valid : far_node_0000101100000.Valid rect_0000101100000 := by decide +kernel

private def rect_0000101100001 : RayRectangle := (rect_000010110000.half false true)

private def rect_00001011000010 : RayRectangle := (rect_0000101100001.half true false)

private def far_node_00001011000010 : UniformFarTree := .excluded

private theorem far_node_00001011000010_valid : far_node_00001011000010.Valid rect_00001011000010 := by decide +kernel

private def rect_00001011000011 : RayRectangle := (rect_0000101100001.half true true)

private def rect_000010110000110 : RayRectangle := (rect_00001011000011.half false false)

private def far_node_000010110000110 : UniformFarTree := .excluded

private theorem far_node_000010110000110_valid : far_node_000010110000110.Valid rect_000010110000110 := by decide +kernel

private def rect_000010110000111 : RayRectangle := (rect_00001011000011.half false true)

private def rect_0000101100001110 : RayRectangle := (rect_000010110000111.half true false)

private def far_node_0000101100001110 : UniformFarTree := .excluded

private theorem far_node_0000101100001110_valid : far_node_0000101100001110.Valid rect_0000101100001110 := by decide +kernel

private def rect_0000101100001111 : RayRectangle := (rect_000010110000111.half true true)

private def power_134 : FarPower := ⟨(51/256:ℚ), ⟨⟨(96911121893/1250000000000:ℚ), (387646989209/5000000000000:ℚ)⟩, ⟨51, 32, -3⟩, ⟨96911121893, 78125000000, -4⟩, ⟨387646989209, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_135 : FarPower := ⟨(13/64:ℚ), ⟨⟨(199880249939/2500000000000:ℚ), (799526097309/10000000000000:ℚ)⟩, ⟨13, 8, -3⟩, ⟨199880249939, 156250000000, -4⟩, ⟨799526097309, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_136 : FarPower := ⟨(19/256:ℚ), ⟨⟨(20263515223/1250000000000:ℚ), (810549041/50000000000:ℚ)⟩, ⟨19, 16, -4⟩, ⟨20263515223, 19531250000, -6⟩, ⟨810549041, 781250000, -6⟩⟩, by decide +kernel⟩

private def power_137 : FarPower := ⟨(5/64:ℚ), ⟨⟨(87918862799/5000000000000:ℚ), (35167903753/2000000000000:ℚ)⟩, ⟨5, 4, -4⟩, ⟨87918862799, 78125000000, -6⟩, ⟨35167903753, 31250000000, -6⟩⟩, by decide +kernel⟩

private def power_138 : FarPower := ⟨(223/256:ℚ), ⟨⟨(1607070822489/2000000000000:ℚ), (8035358548147/10000000000000:ℚ)⟩, ⟨223, 128, -1⟩, ⟨1607070822489, 1000000000000, -1⟩, ⟨8035358548147, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_139 : FarPower := ⟨(225/256:ℚ), ⟨⟨(4074937655049/5000000000000:ℚ), (162997590359/200000000000:ℚ)⟩, ⟨225, 128, -1⟩, ⟨4074937655049, 2500000000000, -1⟩, ⟨162997590359, 100000000000, -1⟩⟩, by decide +kernel⟩

private def power_140 : FarPower := ⟨(287/256:ℚ), ⟨⟨(2996542794059/2500000000000:ℚ), (11986176656547/10000000000000:ℚ)⟩, ⟨287, 256, 0⟩, ⟨2996542794059, 2500000000000, 0⟩, ⟨11986176656547, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_141 : FarPower := ⟨(289/256:ℚ), ⟨⟨(12118828216767/10000000000000:ℚ), (6059417047183/5000000000000:ℚ)⟩, ⟨289, 256, 0⟩, ⟨12118828216767, 10000000000000, 0⟩, ⟨6059417047183, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000101100001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_134,power_135),(power_136,power_137),(power_4,power_5),(power_6,power_7),(power_138,power_139),(power_140,power_141)]

private def far_node_0000101100001111 : UniformFarTree := .leaf (farRanges far_node_0000101100001111_ranges)

private theorem far_node_0000101100001111_valid : far_node_0000101100001111.Valid rect_0000101100001111 := farRanges_valid rect_0000101100001111 far_node_0000101100001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010110000111 : UniformFarTree := .split true far_node_0000101100001110 far_node_0000101100001111

private theorem far_node_000010110000111_valid : far_node_000010110000111.Valid rect_000010110000111 := ⟨far_node_0000101100001110_valid, far_node_0000101100001111_valid⟩

private def far_node_00001011000011 : UniformFarTree := .split false far_node_000010110000110 far_node_000010110000111

private theorem far_node_00001011000011_valid : far_node_00001011000011.Valid rect_00001011000011 := ⟨far_node_000010110000110_valid, far_node_000010110000111_valid⟩

private def far_node_0000101100001 : UniformFarTree := .split true far_node_00001011000010 far_node_00001011000011

private theorem far_node_0000101100001_valid : far_node_0000101100001.Valid rect_0000101100001 := ⟨far_node_00001011000010_valid, far_node_00001011000011_valid⟩

private def far_node_000010110000 : UniformFarTree := .split false far_node_0000101100000 far_node_0000101100001

private theorem far_node_000010110000_valid : far_node_000010110000.Valid rect_000010110000 := ⟨far_node_0000101100000_valid, far_node_0000101100001_valid⟩

private def rect_000010110001 : RayRectangle := (rect_00001011000.half true true)

private def rect_0000101100010 : RayRectangle := (rect_000010110001.half false false)

private def rect_00001011000100 : RayRectangle := (rect_0000101100010.half true false)

private def rect_000010110001000 : RayRectangle := (rect_00001011000100.half false false)

private def far_node_000010110001000 : UniformFarTree := .excluded

private theorem far_node_000010110001000_valid : far_node_000010110001000.Valid rect_000010110001000 := by decide +kernel

private def rect_000010110001001 : RayRectangle := (rect_00001011000100.half false true)

private def rect_0000101100010010 : RayRectangle := (rect_000010110001001.half true false)

private def far_node_0000101100010010 : UniformFarTree := .excluded

private theorem far_node_0000101100010010_valid : far_node_0000101100010010.Valid rect_0000101100010010 := by decide +kernel

private def rect_0000101100010011 : RayRectangle := (rect_000010110001001.half true true)

private def power_142 : FarPower := ⟨(49/256:ℚ), ⟨⟨(363828148001/5000000000000:ℚ), (181915277081/2500000000000:ℚ)⟩, ⟨49, 32, -3⟩, ⟨363828148001, 312500000000, -4⟩, ⟨181915277081, 156250000000, -4⟩⟩, by decide +kernel⟩

private def power_143 : FarPower := ⟨(25/128:ℚ), ⟨⟨(375666656789/5000000000000:ℚ), (75133822177/1000000000000:ℚ)⟩, ⟨25, 16, -3⟩, ⟨375666656789, 312500000000, -4⟩, ⟨75133822177, 62500000000, -4⟩⟩, by decide +kernel⟩

private def power_144 : FarPower := ⟨(21/256:ℚ), ⟨⟨(189974947811/10000000000000:ℚ), (189976848071/10000000000000:ℚ)⟩, ⟨21, 16, -4⟩, ⟨189974947811, 156250000000, -6⟩, ⟨189976848071, 156250000000, -6⟩⟩, by decide +kernel⟩

private def power_145 : FarPower := ⟨(11/128:ℚ), ⟨⟨(204511612743/10000000000000:ℚ), (204513620353/10000000000000:ℚ)⟩, ⟨11, 8, -4⟩, ⟨204511612743, 156250000000, -6⟩, ⟨204513620353, 156250000000, -6⟩⟩, by decide +kernel⟩

private def power_146 : FarPower := ⟨(227/256:ℚ), ⟨⟨(8264993537733/10000000000000:ℚ), (2066249378113/2500000000000:ℚ)⟩, ⟨227, 128, -1⟩, ⟨8264993537733, 5000000000000, -1⟩, ⟨2066249378113, 1250000000000, -1⟩⟩, by decide +kernel⟩

private def power_147 : FarPower := ⟨(229/256:ℚ), ⟨⟨(8380706606493/10000000000000:ℚ), (4190355171399/5000000000000:ℚ)⟩, ⟨229, 128, -1⟩, ⟨8380706606493, 5000000000000, -1⟩, ⟨4190355171399, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_148 : FarPower := ⟨(283/256:ℚ), ⟨⟨(11722477651059/10000000000000:ℚ), (732655147043/625000000000:ℚ)⟩, ⟨283, 256, 0⟩, ⟨11722477651059, 10000000000000, 0⟩, ⟨732655147043, 625000000000, 0⟩⟩, by decide +kernel⟩

private def power_149 : FarPower := ⟨(285/256:ℚ), ⟨⟨(2963513449533/2500000000000:ℚ), (11854058886453/10000000000000:ℚ)⟩, ⟨285, 256, 0⟩, ⟨2963513449533, 2500000000000, 0⟩, ⟨11854058886453, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000101100010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_142,power_143),(power_144,power_145),(power_4,power_5),(power_6,power_7),(power_146,power_147),(power_148,power_149)]

private def far_node_0000101100010011 : UniformFarTree := .leaf (farRanges far_node_0000101100010011_ranges)

private theorem far_node_0000101100010011_valid : far_node_0000101100010011.Valid rect_0000101100010011 := farRanges_valid rect_0000101100010011 far_node_0000101100010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010110001001 : UniformFarTree := .split true far_node_0000101100010010 far_node_0000101100010011

private theorem far_node_000010110001001_valid : far_node_000010110001001.Valid rect_000010110001001 := ⟨far_node_0000101100010010_valid, far_node_0000101100010011_valid⟩

private def far_node_00001011000100 : UniformFarTree := .split false far_node_000010110001000 far_node_000010110001001

private theorem far_node_00001011000100_valid : far_node_00001011000100.Valid rect_00001011000100 := ⟨far_node_000010110001000_valid, far_node_000010110001001_valid⟩

private def rect_00001011000101 : RayRectangle := (rect_0000101100010.half true true)

private def rect_000010110001010 : RayRectangle := (rect_00001011000101.half false false)

private def rect_0000101100010100 : RayRectangle := (rect_000010110001010.half true false)

private def far_node_0000101100010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_142),(power_145,power_14),(power_4,power_5),(power_6,power_7),(power_147,power_16),(power_19,power_148)]

private def far_node_0000101100010100 : UniformFarTree := .leaf (farRanges far_node_0000101100010100_ranges)

private theorem far_node_0000101100010100_valid : far_node_0000101100010100.Valid rect_0000101100010100 := farRanges_valid rect_0000101100010100 far_node_0000101100010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000101100010101 : RayRectangle := (rect_000010110001010.half true true)

private def power_150 : FarPower := ⟨(115/128:ℚ), ⟨⟨(843878552971/1000000000000:ℚ), (4219394572413/5000000000000:ℚ)⟩, ⟨115, 64, -1⟩, ⟨843878552971, 500000000000, -1⟩, ⟨4219394572413, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_151 : FarPower := ⟨(141/128:ℚ), ⟨⟨(582844651681/500000000000:ℚ), (2914224385973/2500000000000:ℚ)⟩, ⟨141, 128, 0⟩, ⟨582844651681, 500000000000, 0⟩, ⟨2914224385973, 2500000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000101100010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_142),(power_14,power_15),(power_36,power_37),(power_38,power_39),(power_150,power_70),(power_71,power_151)]

private def far_node_0000101100010101 : UniformFarTree := .leaf (farRanges far_node_0000101100010101_ranges)

private theorem far_node_0000101100010101_valid : far_node_0000101100010101.Valid rect_0000101100010101 := farRanges_valid rect_0000101100010101 far_node_0000101100010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010110001010 : UniformFarTree := .split true far_node_0000101100010100 far_node_0000101100010101

private theorem far_node_000010110001010_valid : far_node_000010110001010.Valid rect_000010110001010 := ⟨far_node_0000101100010100_valid, far_node_0000101100010101_valid⟩

private def rect_000010110001011 : RayRectangle := (rect_00001011000101.half false true)

private def power_152 : FarPower := ⟨(57/64:ℚ), ⟨⟨(8322775852709/10000000000000:ℚ), (4161389854441/5000000000000:ℚ)⟩, ⟨57, 32, -1⟩, ⟨8322775852709, 5000000000000, -1⟩, ⟨4161389854441, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_153 : FarPower := ⟨(71/64:ℚ), ⟨⟨(11788197972071/10000000000000:ℚ), (11788202866383/10000000000000:ℚ)⟩, ⟨71, 64, 0⟩, ⟨11788197972071, 10000000000000, 0⟩, ⟨11788202866383, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010110001011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_142,power_143),(power_145,power_15),(power_36,power_44),(power_45,power_39),(power_152,power_16),(power_19,power_153)]

private def far_node_000010110001011 : UniformFarTree := .leaf (farRanges far_node_000010110001011_ranges)

private theorem far_node_000010110001011_valid : far_node_000010110001011.Valid rect_000010110001011 := farRanges_valid rect_000010110001011 far_node_000010110001011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011000101 : UniformFarTree := .split false far_node_000010110001010 far_node_000010110001011

private theorem far_node_00001011000101_valid : far_node_00001011000101.Valid rect_00001011000101 := ⟨far_node_000010110001010_valid, far_node_000010110001011_valid⟩

private def far_node_0000101100010 : UniformFarTree := .split true far_node_00001011000100 far_node_00001011000101

private theorem far_node_0000101100010_valid : far_node_0000101100010.Valid rect_0000101100010 := ⟨far_node_00001011000100_valid, far_node_00001011000101_valid⟩

private def rect_0000101100011 : RayRectangle := (rect_000010110001.half false true)

private def rect_00001011000110 : RayRectangle := (rect_0000101100011.half true false)

private def rect_000010110001100 : RayRectangle := (rect_00001011000110.half false false)

private def rect_0000101100011000 : RayRectangle := (rect_000010110001100.half true false)

private def far_node_0000101100011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_134),(power_137,power_144),(power_4,power_5),(power_6,power_7),(power_139,power_146),(power_149,power_140)]

private def far_node_0000101100011000 : UniformFarTree := .leaf (farRanges far_node_0000101100011000_ranges)

private theorem far_node_0000101100011000_valid : far_node_0000101100011000.Valid rect_0000101100011000 := farRanges_valid rect_0000101100011000 far_node_0000101100011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000101100011001 : RayRectangle := (rect_000010110001100.half true true)

private def power_154 : FarPower := ⟨(113/128:ℚ), ⟨⟨(4103679966307/5000000000000:ℚ), (8207364024559/10000000000000:ℚ)⟩, ⟨113, 64, -1⟩, ⟨4103679966307, 2500000000000, -1⟩, ⟨8207364024559, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_155 : FarPower := ⟨(143/128:ℚ), ⟨⟨(11920044931707/10000000000000:ℚ), (37250156923/31250000000:ℚ)⟩, ⟨143, 128, 0⟩, ⟨11920044931707, 10000000000000, 0⟩, ⟨37250156923, 31250000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000101100011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_134),(power_144,power_145),(power_36,power_37),(power_38,power_39),(power_154,power_152),(power_153,power_155)]

private def far_node_0000101100011001 : UniformFarTree := .leaf (farRanges far_node_0000101100011001_ranges)

private theorem far_node_0000101100011001_valid : far_node_0000101100011001.Valid rect_0000101100011001 := farRanges_valid rect_0000101100011001 far_node_0000101100011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010110001100 : UniformFarTree := .split true far_node_0000101100011000 far_node_0000101100011001

private theorem far_node_000010110001100_valid : far_node_000010110001100.Valid rect_000010110001100 := ⟨far_node_0000101100011000_valid, far_node_0000101100011001_valid⟩

private def rect_000010110001101 : RayRectangle := (rect_00001011000110.half false true)

private def power_156 : FarPower := ⟨(7/8:ℚ), ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_157 : FarPower := ⟨(9/8:ℚ), ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010110001101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_134,power_135),(power_137,power_145),(power_36,power_44),(power_45,power_39),(power_156,power_146),(power_149,power_157)]

private def far_node_000010110001101 : UniformFarTree := .leaf (farRanges far_node_000010110001101_ranges)

private theorem far_node_000010110001101_valid : far_node_000010110001101.Valid rect_000010110001101 := farRanges_valid rect_000010110001101 far_node_000010110001101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011000110 : UniformFarTree := .split false far_node_000010110001100 far_node_000010110001101

private theorem far_node_00001011000110_valid : far_node_00001011000110.Valid rect_00001011000110 := ⟨far_node_000010110001100_valid, far_node_000010110001101_valid⟩

private def rect_00001011000111 : RayRectangle := (rect_0000101100011.half true true)

private def rect_000010110001110 : RayRectangle := (rect_00001011000111.half false false)

private def far_node_000010110001110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_134),(power_145,power_15),(power_5,power_52),(power_53,power_6),(power_146,power_150),(power_151,power_149)]

private def far_node_000010110001110 : UniformFarTree := .leaf (farRanges far_node_000010110001110_ranges)

private theorem far_node_000010110001110_valid : far_node_000010110001110.Valid rect_000010110001110 := farRanges_valid rect_000010110001110 far_node_000010110001110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110001111 : RayRectangle := (rect_00001011000111.half false true)

private def far_node_000010110001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_134,power_135),(power_145,power_15),(power_37,power_54),(power_55,power_38),(power_154,power_147),(power_148,power_155)]

private def far_node_000010110001111 : UniformFarTree := .leaf (farRanges far_node_000010110001111_ranges)

private theorem far_node_000010110001111_valid : far_node_000010110001111.Valid rect_000010110001111 := farRanges_valid rect_000010110001111 far_node_000010110001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011000111 : UniformFarTree := .split false far_node_000010110001110 far_node_000010110001111

private theorem far_node_00001011000111_valid : far_node_00001011000111.Valid rect_00001011000111 := ⟨far_node_000010110001110_valid, far_node_000010110001111_valid⟩

private def far_node_0000101100011 : UniformFarTree := .split true far_node_00001011000110 far_node_00001011000111

private theorem far_node_0000101100011_valid : far_node_0000101100011.Valid rect_0000101100011 := ⟨far_node_00001011000110_valid, far_node_00001011000111_valid⟩

private def far_node_000010110001 : UniformFarTree := .split false far_node_0000101100010 far_node_0000101100011

private theorem far_node_000010110001_valid : far_node_000010110001.Valid rect_000010110001 := ⟨far_node_0000101100010_valid, far_node_0000101100011_valid⟩

private def far_node_00001011000 : UniformFarTree := .split true far_node_000010110000 far_node_000010110001

private theorem far_node_00001011000_valid : far_node_00001011000.Valid rect_00001011000 := ⟨far_node_000010110000_valid, far_node_000010110001_valid⟩

private def rect_00001011001 : RayRectangle := (rect_0000101100.half false true)

private def rect_000010110010 : RayRectangle := (rect_00001011001.half true false)

private def rect_0000101100100 : RayRectangle := (rect_000010110010.half false false)

private def rect_00001011001000 : RayRectangle := (rect_0000101100100.half true false)

private def rect_000010110010000 : RayRectangle := (rect_00001011001000.half false false)

private def far_node_000010110010000 : UniformFarTree := .excluded

private theorem far_node_000010110010000_valid : far_node_000010110010000.Valid rect_000010110010000 := by decide +kernel

private def rect_000010110010001 : RayRectangle := (rect_00001011001000.half false true)

private def rect_0000101100100010 : RayRectangle := (rect_000010110010001.half true false)

private def far_node_0000101100100010 : UniformFarTree := .excluded

private theorem far_node_0000101100100010_valid : far_node_0000101100100010.Valid rect_0000101100100010 := by decide +kernel

private def rect_0000101100100011 : RayRectangle := (rect_000010110010001.half true true)

private def power_158 : FarPower := ⟨(53/256:ℚ), ⟨⟨(824027168901/10000000000000:ℚ), (412016179957/5000000000000:ℚ)⟩, ⟨53, 32, -3⟩, ⟨824027168901, 625000000000, -4⟩, ⟨412016179957, 312500000000, -4⟩⟩, by decide +kernel⟩

private def power_159 : FarPower := ⟨(27/128:ℚ), ⟨⟨(21220133091/250000000000:ℚ), (848810607281/10000000000000:ℚ)⟩, ⟨27, 16, -3⟩, ⟨21220133091, 15625000000, -4⟩, ⟨848810607281, 625000000000, -4⟩⟩, by decide +kernel⟩

private def power_160 : FarPower := ⟨(17/256:ℚ), ⟨⟨(135907553851/10000000000000:ℚ), (135909028167/10000000000000:ℚ)⟩, ⟨17, 16, -4⟩, ⟨135907553851, 78125000000, -7⟩, ⟨135909028167, 78125000000, -7⟩⟩, by decide +kernel⟩

private def power_161 : FarPower := ⟨(9/128:ℚ), ⟨⟨(37198728129/2500000000000:ℚ), (74398246307/5000000000000:ℚ)⟩, ⟨9, 8, -4⟩, ⟨37198728129, 19531250000, -7⟩, ⟨74398246307, 39062500000, -7⟩⟩, by decide +kernel⟩

private def power_162 : FarPower := ⟨(219/256:ℚ), ⟨⟨(195202792541/250000000000:ℚ), (976014572151/1250000000000:ℚ)⟩, ⟨219, 128, -1⟩, ⟨195202792541, 125000000000, -1⟩, ⟨976014572151, 625000000000, -1⟩⟩, by decide +kernel⟩

private def power_163 : FarPower := ⟨(221/256:ℚ), ⟨⟨(3960716080667/5000000000000:ℚ), (990179602451/1250000000000:ℚ)⟩, ⟨221, 128, -1⟩, ⟨3960716080667, 2500000000000, -1⟩, ⟨990179602451, 625000000000, -1⟩⟩, by decide +kernel⟩

private def power_164 : FarPower := ⟨(291/256:ℚ), ⟨⟨(765751460407/625000000000:ℚ), (12252029646699/10000000000000:ℚ)⟩, ⟨291, 256, 0⟩, ⟨765751460407, 625000000000, 0⟩, ⟨12252029646699, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_165 : FarPower := ⟨(293/256:ℚ), ⟨⟨(12385755087397/10000000000000:ℚ), (1238576177547/1000000000000:ℚ)⟩, ⟨293, 256, 0⟩, ⟨12385755087397, 10000000000000, 0⟩, ⟨1238576177547, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000101100100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_158,power_159),(power_160,power_161),(power_4,power_5),(power_6,power_7),(power_162,power_163),(power_164,power_165)]

private def far_node_0000101100100011 : UniformFarTree := .leaf (farRanges far_node_0000101100100011_ranges)

private theorem far_node_0000101100100011_valid : far_node_0000101100100011.Valid rect_0000101100100011 := farRanges_valid rect_0000101100100011 far_node_0000101100100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010110010001 : UniformFarTree := .split true far_node_0000101100100010 far_node_0000101100100011

private theorem far_node_000010110010001_valid : far_node_000010110010001.Valid rect_000010110010001 := ⟨far_node_0000101100100010_valid, far_node_0000101100100011_valid⟩

private def far_node_00001011001000 : UniformFarTree := .split false far_node_000010110010000 far_node_000010110010001

private theorem far_node_00001011001000_valid : far_node_00001011001000.Valid rect_00001011001000 := ⟨far_node_000010110010000_valid, far_node_000010110010001_valid⟩

private def rect_00001011001001 : RayRectangle := (rect_0000101100100.half true true)

private def rect_000010110010010 : RayRectangle := (rect_00001011001001.half false false)

private def far_node_000010110010010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_158),(power_161,power_137),(power_4,power_37),(power_38,power_7),(power_163,power_156),(power_157,power_164)]

private def far_node_000010110010010 : UniformFarTree := .leaf (farRanges far_node_000010110010010_ranges)

private theorem far_node_000010110010010_valid : far_node_000010110010010.Valid rect_000010110010010 := farRanges_valid rect_000010110010010 far_node_000010110010010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110010011 : RayRectangle := (rect_00001011001001.half false true)

private def power_166 : FarPower := ⟨(55/64:ℚ), ⟨⟨(7864696603633/10000000000000:ℚ), (7864701371213/10000000000000:ℚ)⟩, ⟨55, 32, -1⟩, ⟨7864696603633, 5000000000000, -1⟩, ⟨7864701371213, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_167 : FarPower := ⟨(73/64:ℚ), ⟨⟨(3079705562777/2500000000000:ℚ), (492753149383/400000000000:ℚ)⟩, ⟨73, 64, 0⟩, ⟨3079705562777, 2500000000000, 0⟩, ⟨492753149383, 400000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010110010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_158,power_159),(power_161,power_137),(power_36,power_44),(power_45,power_39),(power_166,power_138),(power_141,power_167)]

private def far_node_000010110010011 : UniformFarTree := .leaf (farRanges far_node_000010110010011_ranges)

private theorem far_node_000010110010011_valid : far_node_000010110010011.Valid rect_000010110010011 := farRanges_valid rect_000010110010011 far_node_000010110010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011001001 : UniformFarTree := .split false far_node_000010110010010 far_node_000010110010011

private theorem far_node_00001011001001_valid : far_node_00001011001001.Valid rect_00001011001001 := ⟨far_node_000010110010010_valid, far_node_000010110010011_valid⟩

private def far_node_0000101100100 : UniformFarTree := .split true far_node_00001011001000 far_node_00001011001001

private theorem far_node_0000101100100_valid : far_node_0000101100100.Valid rect_0000101100100 := ⟨far_node_00001011001000_valid, far_node_00001011001001_valid⟩

private def rect_0000101100101 : RayRectangle := (rect_000010110010.half false true)

private def rect_00001011001010 : RayRectangle := (rect_0000101100101.half true false)

private def rect_000010110010100 : RayRectangle := (rect_00001011001010.half false false)

private def far_node_000010110010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_78),(power_81,power_161),(power_4,power_37),(power_38,power_7),(power_85,power_166),(power_167,power_86)]

private def far_node_000010110010100 : UniformFarTree := .leaf (farRanges far_node_000010110010100_ranges)

private theorem far_node_000010110010100_valid : far_node_000010110010100.Valid rect_000010110010100 := farRanges_valid rect_000010110010100 far_node_000010110010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110010101 : RayRectangle := (rect_00001011001010.half false true)

private def far_node_000010110010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_78,power_79),(power_81,power_161),(power_36,power_44),(power_45,power_39),(power_110,power_162),(power_165,power_111)]

private def far_node_000010110010101 : UniformFarTree := .leaf (farRanges far_node_000010110010101_ranges)

private theorem far_node_000010110010101_valid : far_node_000010110010101.Valid rect_000010110010101 := farRanges_valid rect_000010110010101 far_node_000010110010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011001010 : UniformFarTree := .split false far_node_000010110010100 far_node_000010110010101

private theorem far_node_00001011001010_valid : far_node_00001011001010.Valid rect_00001011001010 := ⟨far_node_000010110010100_valid, far_node_000010110010101_valid⟩

private def rect_00001011001011 : RayRectangle := (rect_0000101100101.half true true)

private def rect_000010110010110 : RayRectangle := (rect_00001011001011.half false false)

private def power_168 : FarPower := ⟨(111/128:ℚ), ⟨⟨(3989159045719/5000000000000:ℚ), (1595664527817/2000000000000:ℚ)⟩, ⟨111, 64, -1⟩, ⟨3989159045719, 2500000000000, -1⟩, ⟨1595664527817, 1000000000000, -1⟩⟩, by decide +kernel⟩

private def power_169 : FarPower := ⟨(145/128:ℚ), ⟨⟨(12185358624469/10000000000000:ℚ), (121853647027/100000000000:ℚ)⟩, ⟨145, 128, 0⟩, ⟨12185358624469, 10000000000000, 0⟩, ⟨121853647027, 100000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010110010110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_78),(power_161,power_137),(power_5,power_52),(power_53,power_6),(power_162,power_168),(power_169,power_165)]

private def far_node_000010110010110 : UniformFarTree := .leaf (farRanges far_node_000010110010110_ranges)

private theorem far_node_000010110010110_valid : far_node_000010110010110.Valid rect_000010110010110 := farRanges_valid rect_000010110010110 far_node_000010110010110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110010111 : RayRectangle := (rect_00001011001011.half false true)

private def power_170 : FarPower := ⟨(109/128:ℚ), ⟨⟨(775167774049/1000000000000:ℚ), (7751682722727/10000000000000:ℚ)⟩, ⟨109, 64, -1⟩, ⟨775167774049, 500000000000, -1⟩, ⟨7751682722727, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_171 : FarPower := ⟨(147/128:ℚ), ⟨⟨(6226410842723/5000000000000:ℚ), (12452828579449/10000000000000:ℚ)⟩, ⟨147, 128, 0⟩, ⟨6226410842723, 5000000000000, 0⟩, ⟨12452828579449, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_000010110010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_78,power_79),(power_161,power_137),(power_37,power_54),(power_55,power_38),(power_170,power_163),(power_164,power_171)]

private def far_node_000010110010111 : UniformFarTree := .leaf (farRanges far_node_000010110010111_ranges)

private theorem far_node_000010110010111_valid : far_node_000010110010111.Valid rect_000010110010111 := farRanges_valid rect_000010110010111 far_node_000010110010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011001011 : UniformFarTree := .split false far_node_000010110010110 far_node_000010110010111

private theorem far_node_00001011001011_valid : far_node_00001011001011.Valid rect_00001011001011 := ⟨far_node_000010110010110_valid, far_node_000010110010111_valid⟩

private def far_node_0000101100101 : UniformFarTree := .split true far_node_00001011001010 far_node_00001011001011

private theorem far_node_0000101100101_valid : far_node_0000101100101.Valid rect_0000101100101 := ⟨far_node_00001011001010_valid, far_node_00001011001011_valid⟩

private def far_node_000010110010 : UniformFarTree := .split false far_node_0000101100100 far_node_0000101100101

private theorem far_node_000010110010_valid : far_node_000010110010.Valid rect_000010110010 := ⟨far_node_0000101100100_valid, far_node_0000101100101_valid⟩

private def rect_000010110011 : RayRectangle := (rect_00001011001.half true true)

private def rect_0000101100110 : RayRectangle := (rect_000010110011.half false false)

private def rect_00001011001100 : RayRectangle := (rect_0000101100110.half true false)

private def rect_000010110011000 : RayRectangle := (rect_00001011001100.half false false)

private def far_node_000010110011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_158),(power_137,power_145),(power_5,power_52),(power_53,power_6),(power_138,power_154),(power_155,power_141)]

private def far_node_000010110011000 : UniformFarTree := .leaf (farRanges far_node_000010110011000_ranges)

private theorem far_node_000010110011000_valid : far_node_000010110011000.Valid rect_000010110011000 := farRanges_valid rect_000010110011000 far_node_000010110011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110011001 : RayRectangle := (rect_00001011001100.half false true)

private def far_node_000010110011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_158,power_159),(power_137,power_145),(power_37,power_54),(power_55,power_38),(power_168,power_139),(power_140,power_169)]

private def far_node_000010110011001 : UniformFarTree := .leaf (farRanges far_node_000010110011001_ranges)

private theorem far_node_000010110011001_valid : far_node_000010110011001.Valid rect_000010110011001 := farRanges_valid rect_000010110011001 far_node_000010110011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011001100 : UniformFarTree := .split false far_node_000010110011000 far_node_000010110011001

private theorem far_node_00001011001100_valid : far_node_00001011001100.Valid rect_00001011001100 := ⟨far_node_000010110011000_valid, far_node_000010110011001_valid⟩

private def rect_00001011001101 : RayRectangle := (rect_0000101100110.half true true)

private def rect_000010110011010 : RayRectangle := (rect_00001011001101.half false false)

private def far_node_000010110011010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_158),(power_145,power_15),(power_44,power_72),(power_73,power_45),(power_139,power_152),(power_153,power_140)]

private def far_node_000010110011010 : UniformFarTree := .leaf (farRanges far_node_000010110011010_ranges)

private theorem far_node_000010110011010_valid : far_node_000010110011010.Valid rect_000010110011010 := farRanges_valid rect_000010110011010 far_node_000010110011010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110011011 : RayRectangle := (rect_00001011001101.half false true)

private def far_node_000010110011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_158,power_159),(power_145,power_15),(power_52,power_74),(power_75,power_53),(power_156,power_146),(power_149,power_157)]

private def far_node_000010110011011 : UniformFarTree := .leaf (farRanges far_node_000010110011011_ranges)

private theorem far_node_000010110011011_valid : far_node_000010110011011.Valid rect_000010110011011 := farRanges_valid rect_000010110011011 far_node_000010110011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011001101 : UniformFarTree := .split false far_node_000010110011010 far_node_000010110011011

private theorem far_node_00001011001101_valid : far_node_00001011001101.Valid rect_00001011001101 := ⟨far_node_000010110011010_valid, far_node_000010110011011_valid⟩

private def far_node_0000101100110 : UniformFarTree := .split true far_node_00001011001100 far_node_00001011001101

private theorem far_node_0000101100110_valid : far_node_0000101100110.Valid rect_0000101100110 := ⟨far_node_00001011001100_valid, far_node_00001011001101_valid⟩

private def rect_0000101100111 : RayRectangle := (rect_000010110011.half false true)

private def rect_00001011001110 : RayRectangle := (rect_0000101100111.half true false)

private def rect_000010110011100 : RayRectangle := (rect_00001011001110.half false false)

private def far_node_000010110011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_78),(power_137,power_145),(power_44,power_72),(power_73,power_45),(power_163,power_156),(power_157,power_164)]

private def far_node_000010110011100 : UniformFarTree := .leaf (farRanges far_node_000010110011100_ranges)

private theorem far_node_000010110011100_valid : far_node_000010110011100.Valid rect_000010110011100 := farRanges_valid rect_000010110011100 far_node_000010110011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110011101 : RayRectangle := (rect_00001011001110.half false true)

private def far_node_000010110011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_78,power_79),(power_137,power_145),(power_52,power_74),(power_75,power_53),(power_166,power_138),(power_141,power_167)]

private def far_node_000010110011101 : UniformFarTree := .leaf (farRanges far_node_000010110011101_ranges)

private theorem far_node_000010110011101_valid : far_node_000010110011101.Valid rect_000010110011101 := farRanges_valid rect_000010110011101 far_node_000010110011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011001110 : UniformFarTree := .split false far_node_000010110011100 far_node_000010110011101

private theorem far_node_00001011001110_valid : far_node_00001011001110.Valid rect_00001011001110 := ⟨far_node_000010110011100_valid, far_node_000010110011101_valid⟩

private def rect_00001011001111 : RayRectangle := (rect_0000101100111.half true true)

private def far_node_00001011001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_145,power_15),(power_54,power_76),(power_77,power_55),(power_168,power_154),(power_155,power_169)]

private def far_node_00001011001111 : UniformFarTree := .leaf (farRanges far_node_00001011001111_ranges)

private theorem far_node_00001011001111_valid : far_node_00001011001111.Valid rect_00001011001111 := farRanges_valid rect_00001011001111 far_node_00001011001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101100111 : UniformFarTree := .split true far_node_00001011001110 far_node_00001011001111

private theorem far_node_0000101100111_valid : far_node_0000101100111.Valid rect_0000101100111 := ⟨far_node_00001011001110_valid, far_node_00001011001111_valid⟩

private def far_node_000010110011 : UniformFarTree := .split false far_node_0000101100110 far_node_0000101100111

private theorem far_node_000010110011_valid : far_node_000010110011.Valid rect_000010110011 := ⟨far_node_0000101100110_valid, far_node_0000101100111_valid⟩

private def far_node_00001011001 : UniformFarTree := .split true far_node_000010110010 far_node_000010110011

private theorem far_node_00001011001_valid : far_node_00001011001.Valid rect_00001011001 := ⟨far_node_000010110010_valid, far_node_000010110011_valid⟩

private def far_node_0000101100 : UniformFarTree := .split false far_node_00001011000 far_node_00001011001

private theorem far_node_0000101100_valid : far_node_0000101100.Valid rect_0000101100 := ⟨far_node_00001011000_valid, far_node_00001011001_valid⟩

private def rect_0000101101 : RayRectangle := (rect_000010110.half true true)

private def rect_00001011010 : RayRectangle := (rect_0000101101.half false false)

private def rect_000010110100 : RayRectangle := (rect_00001011010.half true false)

private def rect_0000101101000 : RayRectangle := (rect_000010110100.half false false)

private def rect_00001011010000 : RayRectangle := (rect_0000101101000.half true false)

private def rect_000010110100000 : RayRectangle := (rect_00001011010000.half false false)

private def far_node_000010110100000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_142),(power_15,power_59),(power_5,power_52),(power_53,power_6),(power_16,power_68),(power_69,power_19)]

private def far_node_000010110100000 : UniformFarTree := .leaf (farRanges far_node_000010110100000_ranges)

private theorem far_node_000010110100000_valid : far_node_000010110100000.Valid rect_000010110100000 := farRanges_valid rect_000010110100000 far_node_000010110100000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110100001 : RayRectangle := (rect_00001011010000.half false true)

private def far_node_000010110100001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_142,power_143),(power_15,power_59),(power_37,power_54),(power_55,power_38),(power_150,power_17),(power_18,power_151)]

private def far_node_000010110100001 : UniformFarTree := .leaf (farRanges far_node_000010110100001_ranges)

private theorem far_node_000010110100001_valid : far_node_000010110100001.Valid rect_000010110100001 := farRanges_valid rect_000010110100001 far_node_000010110100001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011010000 : UniformFarTree := .split false far_node_000010110100000 far_node_000010110100001

private theorem far_node_00001011010000_valid : far_node_00001011010000.Valid rect_00001011010000 := ⟨far_node_000010110100000_valid, far_node_000010110100001_valid⟩

private def rect_00001011010001 : RayRectangle := (rect_0000101101000.half true true)

private def rect_000010110100010 : RayRectangle := (rect_00001011010001.half false false)

private def far_node_000010110100010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_142),(power_59,power_23),(power_44,power_72),(power_73,power_45),(power_17,power_66),(power_67,power_18)]

private def far_node_000010110100010 : UniformFarTree := .leaf (farRanges far_node_000010110100010_ranges)

private theorem far_node_000010110100010_valid : far_node_000010110100010.Valid rect_000010110100010 := farRanges_valid rect_000010110100010 far_node_000010110100010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110100011 : RayRectangle := (rect_00001011010001.half false true)

private def far_node_000010110100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_142,power_143),(power_59,power_23),(power_52,power_74),(power_75,power_53),(power_70,power_60),(power_63,power_71)]

private def far_node_000010110100011 : UniformFarTree := .leaf (farRanges far_node_000010110100011_ranges)

private theorem far_node_000010110100011_valid : far_node_000010110100011.Valid rect_000010110100011 := farRanges_valid rect_000010110100011 far_node_000010110100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011010001 : UniformFarTree := .split false far_node_000010110100010 far_node_000010110100011

private theorem far_node_00001011010001_valid : far_node_00001011010001.Valid rect_00001011010001 := ⟨far_node_000010110100010_valid, far_node_000010110100011_valid⟩

private def far_node_0000101101000 : UniformFarTree := .split true far_node_00001011010000 far_node_00001011010001

private theorem far_node_0000101101000_valid : far_node_0000101101000.Valid rect_0000101101000 := ⟨far_node_00001011010000_valid, far_node_00001011010001_valid⟩

private def rect_0000101101001 : RayRectangle := (rect_000010110100.half false true)

private def rect_00001011010010 : RayRectangle := (rect_0000101101001.half true false)

private def rect_000010110100100 : RayRectangle := (rect_00001011010010.half false false)

private def far_node_000010110100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_134),(power_15,power_59),(power_44,power_72),(power_73,power_45),(power_147,power_70),(power_71,power_148)]

private def far_node_000010110100100 : UniformFarTree := .leaf (farRanges far_node_000010110100100_ranges)

private theorem far_node_000010110100100_valid : far_node_000010110100100.Valid rect_000010110100100 := farRanges_valid rect_000010110100100 far_node_000010110100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010110100101 : RayRectangle := (rect_00001011010010.half false true)

private def far_node_000010110100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_134,power_135),(power_15,power_59),(power_52,power_74),(power_75,power_53),(power_152,power_16),(power_19,power_153)]

private def far_node_000010110100101 : UniformFarTree := .leaf (farRanges far_node_000010110100101_ranges)

private theorem far_node_000010110100101_valid : far_node_000010110100101.Valid rect_000010110100101 := farRanges_valid rect_000010110100101 far_node_000010110100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011010010 : UniformFarTree := .split false far_node_000010110100100 far_node_000010110100101

private theorem far_node_00001011010010_valid : far_node_00001011010010.Valid rect_00001011010010 := ⟨far_node_000010110100100_valid, far_node_000010110100101_valid⟩

private def rect_00001011010011 : RayRectangle := (rect_0000101101001.half true true)

private def far_node_00001011010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_59,power_23),(power_54,power_76),(power_77,power_55),(power_150,power_68),(power_69,power_151)]

private def far_node_00001011010011 : UniformFarTree := .leaf (farRanges far_node_00001011010011_ranges)

private theorem far_node_00001011010011_valid : far_node_00001011010011.Valid rect_00001011010011 := farRanges_valid rect_00001011010011 far_node_00001011010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101001 : UniformFarTree := .split true far_node_00001011010010 far_node_00001011010011

private theorem far_node_0000101101001_valid : far_node_0000101101001.Valid rect_0000101101001 := ⟨far_node_00001011010010_valid, far_node_00001011010011_valid⟩

private def far_node_000010110100 : UniformFarTree := .split false far_node_0000101101000 far_node_0000101101001

private theorem far_node_000010110100_valid : far_node_000010110100.Valid rect_000010110100 := ⟨far_node_0000101101000_valid, far_node_0000101101001_valid⟩

private def rect_000010110101 : RayRectangle := (rect_00001011010.half true true)

private def rect_0000101101010 : RayRectangle := (rect_000010110101.half false false)

private def rect_00001011010100 : RayRectangle := (rect_0000101101010.half true false)

private def far_node_00001011010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_23,power_31),(power_54,power_76),(power_77,power_55),(power_68,power_64),(power_65,power_69)]

private def far_node_00001011010100 : UniformFarTree := .leaf (farRanges far_node_00001011010100_ranges)

private theorem far_node_00001011010100_valid : far_node_00001011010100.Valid rect_00001011010100 := farRanges_valid rect_00001011010100 far_node_00001011010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011010101 : RayRectangle := (rect_0000101101010.half true true)

private def power_172 : FarPower := ⟨(169/128:ℚ), ⟨⟨(3883361373559/2500000000000:ℚ), (7766731379633/5000000000000:ℚ)⟩, ⟨169, 128, 0⟩, ⟨3883361373559, 2500000000000, 0⟩, ⟨7766731379633, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_173 : FarPower := ⟨(87/128:ℚ), ⟨⟨(1355677096893/2500000000000:ℚ), (5422716762893/10000000000000:ℚ)⟩, ⟨87, 64, -1⟩, ⟨1355677096893, 1250000000000, -1⟩, ⟨5422716762893, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00001011010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_31,power_3),(power_74,power_172),(power_173,power_75),(power_66,power_50),(power_51,power_67)]

private def far_node_00001011010101 : UniformFarTree := .leaf (farRanges far_node_00001011010101_ranges)

private theorem far_node_00001011010101_valid : far_node_00001011010101.Valid rect_00001011010101 := farRanges_valid rect_00001011010101 far_node_00001011010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101010 : UniformFarTree := .split true far_node_00001011010100 far_node_00001011010101

private theorem far_node_0000101101010_valid : far_node_0000101101010.Valid rect_0000101101010 := ⟨far_node_00001011010100_valid, far_node_00001011010101_valid⟩

private def rect_0000101101011 : RayRectangle := (rect_000010110101.half false true)

private def rect_00001011010110 : RayRectangle := (rect_0000101101011.half true false)

private def far_node_00001011010110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_23,power_31),(power_74,power_172),(power_173,power_75),(power_70,power_66),(power_67,power_71)]

private def far_node_00001011010110 : UniformFarTree := .leaf (farRanges far_node_00001011010110_ranges)

private theorem far_node_00001011010110_valid : far_node_00001011010110.Valid rect_00001011010110 := farRanges_valid rect_00001011010110 far_node_00001011010110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011010111 : RayRectangle := (rect_0000101101011.half true true)

private def power_174 : FarPower := ⟨(85/64:ℚ), ⟨⟨(3135875446063/2000000000000:ℚ), (15679395027561/10000000000000:ℚ)⟩, ⟨85, 64, 0⟩, ⟨3135875446063, 2000000000000, 0⟩, ⟨15679395027561, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_175 : FarPower := ⟨(43/64:ℚ), ⟨⟨(5324250262083/10000000000000:ℚ), (5324258731547/10000000000000:ℚ)⟩, ⟨43, 32, -1⟩, ⟨5324250262083, 5000000000000, -1⟩, ⟨5324258731547, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00001011010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_31,power_3),(power_76,power_174),(power_175,power_77),(power_68,power_64),(power_65,power_69)]

private def far_node_00001011010111 : UniformFarTree := .leaf (farRanges far_node_00001011010111_ranges)

private theorem far_node_00001011010111_valid : far_node_00001011010111.Valid rect_00001011010111 := farRanges_valid rect_00001011010111 far_node_00001011010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101011 : UniformFarTree := .split true far_node_00001011010110 far_node_00001011010111

private theorem far_node_0000101101011_valid : far_node_0000101101011.Valid rect_0000101101011 := ⟨far_node_00001011010110_valid, far_node_00001011010111_valid⟩

private def far_node_000010110101 : UniformFarTree := .split false far_node_0000101101010 far_node_0000101101011

private theorem far_node_000010110101_valid : far_node_000010110101.Valid rect_000010110101 := ⟨far_node_0000101101010_valid, far_node_0000101101011_valid⟩

private def far_node_00001011010 : UniformFarTree := .split true far_node_000010110100 far_node_000010110101

private theorem far_node_00001011010_valid : far_node_00001011010.Valid rect_00001011010 := ⟨far_node_000010110100_valid, far_node_000010110101_valid⟩

private def rect_00001011011 : RayRectangle := (rect_0000101101.half false true)

private def rect_000010110110 : RayRectangle := (rect_00001011011.half true false)

private def rect_0000101101100 : RayRectangle := (rect_000010110110.half false false)

private def rect_00001011011000 : RayRectangle := (rect_0000101101100.half true false)

private def far_node_00001011011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_15,power_59),(power_54,power_76),(power_77,power_55),(power_154,power_150),(power_151,power_155)]

private def far_node_00001011011000 : UniformFarTree := .leaf (farRanges far_node_00001011011000_ranges)

private theorem far_node_00001011011000_valid : far_node_00001011011000.Valid rect_00001011011000 := farRanges_valid rect_00001011011000 far_node_00001011011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011011001 : RayRectangle := (rect_0000101101100.half true true)

private def far_node_00001011011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_59,power_23),(power_74,power_172),(power_173,power_75),(power_152,power_70),(power_71,power_153)]

private def far_node_00001011011001 : UniformFarTree := .leaf (farRanges far_node_00001011011001_ranges)

private theorem far_node_00001011011001_valid : far_node_00001011011001.Valid rect_00001011011001 := farRanges_valid rect_00001011011001 far_node_00001011011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101100 : UniformFarTree := .split true far_node_00001011011000 far_node_00001011011001

private theorem far_node_0000101101100_valid : far_node_0000101101100.Valid rect_0000101101100 := ⟨far_node_00001011011000_valid, far_node_00001011011001_valid⟩

private def rect_0000101101101 : RayRectangle := (rect_000010110110.half false true)

private def rect_00001011011010 : RayRectangle := (rect_0000101101101.half true false)

private def far_node_00001011011010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_15,power_59),(power_74,power_172),(power_173,power_75),(power_156,power_152),(power_153,power_157)]

private def far_node_00001011011010 : UniformFarTree := .leaf (farRanges far_node_00001011011010_ranges)

private theorem far_node_00001011011010_valid : far_node_00001011011010.Valid rect_00001011011010 := farRanges_valid rect_00001011011010 far_node_00001011011010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011011011 : RayRectangle := (rect_0000101101101.half true true)

private def far_node_00001011011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_59,power_23),(power_76,power_174),(power_175,power_77),(power_154,power_150),(power_151,power_155)]

private def far_node_00001011011011 : UniformFarTree := .leaf (farRanges far_node_00001011011011_ranges)

private theorem far_node_00001011011011_valid : far_node_00001011011011.Valid rect_00001011011011 := farRanges_valid rect_00001011011011 far_node_00001011011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101101 : UniformFarTree := .split true far_node_00001011011010 far_node_00001011011011

private theorem far_node_0000101101101_valid : far_node_0000101101101.Valid rect_0000101101101 := ⟨far_node_00001011011010_valid, far_node_00001011011011_valid⟩

private def far_node_000010110110 : UniformFarTree := .split false far_node_0000101101100 far_node_0000101101101

private theorem far_node_000010110110_valid : far_node_000010110110.Valid rect_000010110110 := ⟨far_node_0000101101100_valid, far_node_0000101101101_valid⟩

private def rect_000010110111 : RayRectangle := (rect_00001011011.half true true)

private def rect_0000101101110 : RayRectangle := (rect_000010110111.half false false)

private def rect_00001011011100 : RayRectangle := (rect_0000101101110.half true false)

private def far_node_00001011011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_23,power_31),(power_76,power_174),(power_175,power_77),(power_150,power_68),(power_69,power_151)]

private def far_node_00001011011100 : UniformFarTree := .leaf (farRanges far_node_00001011011100_ranges)

private theorem far_node_00001011011100_valid : far_node_00001011011100.Valid rect_00001011011100 := farRanges_valid rect_00001011011100 far_node_00001011011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011011101 : RayRectangle := (rect_0000101101110.half true true)

private def power_176 : FarPower := ⟨(171/128:ℚ), ⟨⟨(15825811975883/10000000000000:ℚ), (494557197207/312500000000:ℚ)⟩, ⟨171, 128, 0⟩, ⟨15825811975883, 10000000000000, 0⟩, ⟨494557197207, 312500000000, 0⟩⟩, by decide +kernel⟩

private def power_177 : FarPower := ⟨(85/128:ℚ), ⟨⟨(653307447217/1250000000000:ℚ), (5226468136157/10000000000000:ℚ)⟩, ⟨85, 64, -1⟩, ⟨653307447217, 625000000000, -1⟩, ⟨5226468136157, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00001011011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_31,power_3),(power_172,power_176),(power_177,power_173),(power_70,power_66),(power_67,power_71)]

private def far_node_00001011011101 : UniformFarTree := .leaf (farRanges far_node_00001011011101_ranges)

private theorem far_node_00001011011101_valid : far_node_00001011011101.Valid rect_00001011011101 := farRanges_valid rect_00001011011101 far_node_00001011011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101110 : UniformFarTree := .split true far_node_00001011011100 far_node_00001011011101

private theorem far_node_0000101101110_valid : far_node_0000101101110.Valid rect_0000101101110 := ⟨far_node_00001011011100_valid, far_node_00001011011101_valid⟩

private def rect_0000101101111 : RayRectangle := (rect_000010110111.half false true)

private def rect_00001011011110 : RayRectangle := (rect_0000101101111.half true false)

private def far_node_00001011011110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_23,power_31),(power_172,power_176),(power_177,power_173),(power_152,power_70),(power_71,power_153)]

private def far_node_00001011011110 : UniformFarTree := .leaf (farRanges far_node_00001011011110_ranges)

private theorem far_node_00001011011110_valid : far_node_00001011011110.Valid rect_00001011011110 := farRanges_valid rect_00001011011110 far_node_00001011011110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011011111 : RayRectangle := (rect_0000101101111.half true true)

private def power_178 : FarPower := ⟨(43/32:ℚ), ⟨⟨(15972748507963/10000000000000:ℚ), (15972767385479/10000000000000:ℚ)⟩, ⟨43, 32, 0⟩, ⟨15972748507963, 10000000000000, 0⟩, ⟨15972767385479, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_179 : FarPower := ⟨(21/32:ℚ), ⟨⟨(2564669791229/5000000000000:ℚ), (320584264041/625000000000:ℚ)⟩, ⟨21, 16, -1⟩, ⟨2564669791229, 2500000000000, -1⟩, ⟨320584264041, 312500000000, -1⟩⟩, by decide +kernel⟩

private def far_node_00001011011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_31,power_3),(power_174,power_178),(power_179,power_175),(power_150,power_68),(power_69,power_151)]

private def far_node_00001011011111 : UniformFarTree := .leaf (farRanges far_node_00001011011111_ranges)

private theorem far_node_00001011011111_valid : far_node_00001011011111.Valid rect_00001011011111 := farRanges_valid rect_00001011011111 far_node_00001011011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101101111 : UniformFarTree := .split true far_node_00001011011110 far_node_00001011011111

private theorem far_node_0000101101111_valid : far_node_0000101101111.Valid rect_0000101101111 := ⟨far_node_00001011011110_valid, far_node_00001011011111_valid⟩

private def far_node_000010110111 : UniformFarTree := .split false far_node_0000101101110 far_node_0000101101111

private theorem far_node_000010110111_valid : far_node_000010110111.Valid rect_000010110111 := ⟨far_node_0000101101110_valid, far_node_0000101101111_valid⟩

private def far_node_00001011011 : UniformFarTree := .split true far_node_000010110110 far_node_000010110111

private theorem far_node_00001011011_valid : far_node_00001011011.Valid rect_00001011011 := ⟨far_node_000010110110_valid, far_node_000010110111_valid⟩

private def far_node_0000101101 : UniformFarTree := .split false far_node_00001011010 far_node_00001011011

private theorem far_node_0000101101_valid : far_node_0000101101.Valid rect_0000101101 := ⟨far_node_00001011010_valid, far_node_00001011011_valid⟩

private def far_node_000010110 : UniformFarTree := .split true far_node_0000101100 far_node_0000101101

private theorem far_node_000010110_valid : far_node_000010110.Valid rect_000010110 := ⟨far_node_0000101100_valid, far_node_0000101101_valid⟩

private def rect_000010111 : RayRectangle := (rect_00001011.half false true)

private def rect_0000101110 : RayRectangle := (rect_000010111.half true false)

private def rect_00001011100 : RayRectangle := (rect_0000101110.half false false)

private def rect_000010111000 : RayRectangle := (rect_00001011100.half true false)

private def rect_0000101110000 : RayRectangle := (rect_000010111000.half false false)

private def rect_00001011100000 : RayRectangle := (rect_0000101110000.half true false)

private def rect_000010111000000 : RayRectangle := (rect_00001011100000.half false false)

private def far_node_000010111000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_104),(power_81,power_161),(power_5,power_52),(power_53,power_6),(power_113,power_170),(power_171,power_114)]

private def far_node_000010111000000 : UniformFarTree := .leaf (farRanges far_node_000010111000000_ranges)

private theorem far_node_000010111000000_valid : far_node_000010111000000.Valid rect_000010111000000 := farRanges_valid rect_000010111000000 far_node_000010111000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010111000001 : RayRectangle := (rect_00001011100000.half false true)

private def far_node_000010111000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_104,power_105),(power_81,power_161),(power_37,power_54),(power_55,power_38),(power_84,power_85),(power_86,power_87)]

private def far_node_000010111000001 : UniformFarTree := .leaf (farRanges far_node_000010111000001_ranges)

private theorem far_node_000010111000001_valid : far_node_000010111000001.Valid rect_000010111000001 := farRanges_valid rect_000010111000001 far_node_000010111000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011100000 : UniformFarTree := .split false far_node_000010111000000 far_node_000010111000001

private theorem far_node_00001011100000_valid : far_node_00001011100000.Valid rect_00001011100000 := ⟨far_node_000010111000000_valid, far_node_000010111000001_valid⟩

private def rect_00001011100001 : RayRectangle := (rect_0000101110000.half true true)

private def rect_000010111000010 : RayRectangle := (rect_00001011100001.half false false)

private def far_node_000010111000010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_104),(power_161,power_137),(power_44,power_72),(power_73,power_45),(power_85,power_166),(power_167,power_86)]

private def far_node_000010111000010 : UniformFarTree := .leaf (farRanges far_node_000010111000010_ranges)

private theorem far_node_000010111000010_valid : far_node_000010111000010.Valid rect_000010111000010 := farRanges_valid rect_000010111000010 far_node_000010111000010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000010111000011 : RayRectangle := (rect_00001011100001.half false true)

private def far_node_000010111000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_104,power_105),(power_161,power_137),(power_52,power_74),(power_75,power_53),(power_110,power_162),(power_165,power_111)]

private def far_node_000010111000011 : UniformFarTree := .leaf (farRanges far_node_000010111000011_ranges)

private theorem far_node_000010111000011_valid : far_node_000010111000011.Valid rect_000010111000011 := farRanges_valid rect_000010111000011 far_node_000010111000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001011100001 : UniformFarTree := .split false far_node_000010111000010 far_node_000010111000011

private theorem far_node_00001011100001_valid : far_node_00001011100001.Valid rect_00001011100001 := ⟨far_node_000010111000010_valid, far_node_000010111000011_valid⟩

private def far_node_0000101110000 : UniformFarTree := .split true far_node_00001011100000 far_node_00001011100001

private theorem far_node_0000101110000_valid : far_node_0000101110000.Valid rect_0000101110000 := ⟨far_node_00001011100000_valid, far_node_00001011100001_valid⟩

private def rect_0000101110001 : RayRectangle := (rect_000010111000.half false true)

private def rect_00001011100010 : RayRectangle := (rect_0000101110001.half true false)

private def far_node_00001011100010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_81,power_161),(power_44,power_74),(power_75,power_45),(power_112,power_110),(power_111,power_115)]

private def far_node_00001011100010 : UniformFarTree := .leaf (farRanges far_node_00001011100010_ranges)

private theorem far_node_00001011100010_valid : far_node_00001011100010.Valid rect_00001011100010 := farRanges_valid rect_00001011100010 far_node_00001011100010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011100011 : RayRectangle := (rect_0000101110001.half true true)

private def far_node_00001011100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_161,power_137),(power_54,power_76),(power_77,power_55),(power_84,power_170),(power_171,power_87)]

private def far_node_00001011100011 : UniformFarTree := .leaf (farRanges far_node_00001011100011_ranges)

private theorem far_node_00001011100011_valid : far_node_00001011100011.Valid rect_00001011100011 := farRanges_valid rect_00001011100011 far_node_00001011100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110001 : UniformFarTree := .split true far_node_00001011100010 far_node_00001011100011

private theorem far_node_0000101110001_valid : far_node_0000101110001.Valid rect_0000101110001 := ⟨far_node_00001011100010_valid, far_node_00001011100011_valid⟩

private def far_node_000010111000 : UniformFarTree := .split false far_node_0000101110000 far_node_0000101110001

private theorem far_node_000010111000_valid : far_node_000010111000.Valid rect_000010111000 := ⟨far_node_0000101110000_valid, far_node_0000101110001_valid⟩

private def rect_000010111001 : RayRectangle := (rect_00001011100.half true true)

private def rect_0000101110010 : RayRectangle := (rect_000010111001.half false false)

private def rect_00001011100100 : RayRectangle := (rect_0000101110010.half true false)

private def far_node_00001011100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_137,power_145),(power_54,power_76),(power_77,power_55),(power_170,power_168),(power_169,power_171)]

private def far_node_00001011100100 : UniformFarTree := .leaf (farRanges far_node_00001011100100_ranges)

private theorem far_node_00001011100100_valid : far_node_00001011100100.Valid rect_00001011100100 := farRanges_valid rect_00001011100100 far_node_00001011100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011100101 : RayRectangle := (rect_0000101110010.half true true)

private def far_node_00001011100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_145,power_15),(power_74,power_172),(power_173,power_75),(power_166,power_156),(power_157,power_167)]

private def far_node_00001011100101 : UniformFarTree := .leaf (farRanges far_node_00001011100101_ranges)

private theorem far_node_00001011100101_valid : far_node_00001011100101.Valid rect_00001011100101 := farRanges_valid rect_00001011100101 far_node_00001011100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110010 : UniformFarTree := .split true far_node_00001011100100 far_node_00001011100101

private theorem far_node_0000101110010_valid : far_node_0000101110010.Valid rect_0000101110010 := ⟨far_node_00001011100100_valid, far_node_00001011100101_valid⟩

private def rect_0000101110011 : RayRectangle := (rect_000010111001.half false true)

private def rect_00001011100110 : RayRectangle := (rect_0000101110011.half true false)

private def far_node_00001011100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_137,power_145),(power_74,power_172),(power_173,power_75),(power_110,power_166),(power_167,power_111)]

private def far_node_00001011100110 : UniformFarTree := .leaf (farRanges far_node_00001011100110_ranges)

private theorem far_node_00001011100110_valid : far_node_00001011100110.Valid rect_00001011100110 := farRanges_valid rect_00001011100110 far_node_00001011100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011100111 : RayRectangle := (rect_0000101110011.half true true)

private def far_node_00001011100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_145,power_15),(power_76,power_174),(power_175,power_77),(power_170,power_168),(power_169,power_171)]

private def far_node_00001011100111 : UniformFarTree := .leaf (farRanges far_node_00001011100111_ranges)

private theorem far_node_00001011100111_valid : far_node_00001011100111.Valid rect_00001011100111 := farRanges_valid rect_00001011100111 far_node_00001011100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110011 : UniformFarTree := .split true far_node_00001011100110 far_node_00001011100111

private theorem far_node_0000101110011_valid : far_node_0000101110011.Valid rect_0000101110011 := ⟨far_node_00001011100110_valid, far_node_00001011100111_valid⟩

private def far_node_000010111001 : UniformFarTree := .split false far_node_0000101110010 far_node_0000101110011

private theorem far_node_000010111001_valid : far_node_000010111001.Valid rect_000010111001 := ⟨far_node_0000101110010_valid, far_node_0000101110011_valid⟩

private def far_node_00001011100 : UniformFarTree := .split true far_node_000010111000 far_node_000010111001

private theorem far_node_00001011100_valid : far_node_00001011100.Valid rect_00001011100 := ⟨far_node_000010111000_valid, far_node_000010111001_valid⟩

private def rect_00001011101 : RayRectangle := (rect_0000101110.half false true)

private def rect_000010111010 : RayRectangle := (rect_00001011101.half true false)

private def rect_0000101110100 : RayRectangle := (rect_000010111010.half false false)

private def rect_00001011101000 : RayRectangle := (rect_0000101110100.half true false)

private def far_node_00001011101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_81,power_161),(power_54,power_76),(power_77,power_55),(power_106,power_84),(power_87,power_109)]

private def far_node_00001011101000 : UniformFarTree := .leaf (farRanges far_node_00001011101000_ranges)

private theorem far_node_00001011101000_valid : far_node_00001011101000.Valid rect_00001011101000 := farRanges_valid rect_00001011101000 far_node_00001011101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011101001 : RayRectangle := (rect_0000101110100.half true true)

private def far_node_00001011101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_161,power_137),(power_74,power_172),(power_173,power_75),(power_112,power_110),(power_111,power_115)]

private def far_node_00001011101001 : UniformFarTree := .leaf (farRanges far_node_00001011101001_ranges)

private theorem far_node_00001011101001_valid : far_node_00001011101001.Valid rect_00001011101001 := farRanges_valid rect_00001011101001 far_node_00001011101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110100 : UniformFarTree := .split true far_node_00001011101000 far_node_00001011101001

private theorem far_node_0000101110100_valid : far_node_0000101110100.Valid rect_0000101110100 := ⟨far_node_00001011101000_valid, far_node_00001011101001_valid⟩

private def rect_0000101110101 : RayRectangle := (rect_000010111010.half false true)

private def rect_00001011101010 : RayRectangle := (rect_0000101110101.half true false)

private def far_node_00001011101010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_81,power_161),(power_74,power_172),(power_173,power_75),(power_116,power_112),(power_115,power_119)]

private def far_node_00001011101010 : UniformFarTree := .leaf (farRanges far_node_00001011101010_ranges)

private theorem far_node_00001011101010_valid : far_node_00001011101010.Valid rect_00001011101010 := farRanges_valid rect_00001011101010 far_node_00001011101010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011101011 : RayRectangle := (rect_0000101110101.half true true)

private def far_node_00001011101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_161,power_137),(power_76,power_174),(power_175,power_77),(power_106,power_84),(power_87,power_109)]

private def far_node_00001011101011 : UniformFarTree := .leaf (farRanges far_node_00001011101011_ranges)

private theorem far_node_00001011101011_valid : far_node_00001011101011.Valid rect_00001011101011 := farRanges_valid rect_00001011101011 far_node_00001011101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110101 : UniformFarTree := .split true far_node_00001011101010 far_node_00001011101011

private theorem far_node_0000101110101_valid : far_node_0000101110101.Valid rect_0000101110101 := ⟨far_node_00001011101010_valid, far_node_00001011101011_valid⟩

private def far_node_000010111010 : UniformFarTree := .split false far_node_0000101110100 far_node_0000101110101

private theorem far_node_000010111010_valid : far_node_000010111010.Valid rect_000010111010 := ⟨far_node_0000101110100_valid, far_node_0000101110101_valid⟩

private def rect_000010111011 : RayRectangle := (rect_00001011101.half true true)

private def rect_0000101110110 : RayRectangle := (rect_000010111011.half false false)

private def rect_00001011101100 : RayRectangle := (rect_0000101110110.half true false)

private def far_node_00001011101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_137,power_145),(power_76,power_174),(power_175,power_77),(power_84,power_170),(power_171,power_87)]

private def far_node_00001011101100 : UniformFarTree := .leaf (farRanges far_node_00001011101100_ranges)

private theorem far_node_00001011101100_valid : far_node_00001011101100.Valid rect_00001011101100 := farRanges_valid rect_00001011101100 far_node_00001011101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011101101 : RayRectangle := (rect_0000101110110.half true true)

private def far_node_00001011101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_145,power_15),(power_172,power_176),(power_177,power_173),(power_110,power_166),(power_167,power_111)]

private def far_node_00001011101101 : UniformFarTree := .leaf (farRanges far_node_00001011101101_ranges)

private theorem far_node_00001011101101_valid : far_node_00001011101101.Valid rect_00001011101101 := farRanges_valid rect_00001011101101 far_node_00001011101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110110 : UniformFarTree := .split true far_node_00001011101100 far_node_00001011101101

private theorem far_node_0000101110110_valid : far_node_0000101110110.Valid rect_0000101110110 := ⟨far_node_00001011101100_valid, far_node_00001011101101_valid⟩

private def rect_0000101110111 : RayRectangle := (rect_000010111011.half false true)

private def rect_00001011101110 : RayRectangle := (rect_0000101110111.half true false)

private def far_node_00001011101110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_137,power_145),(power_172,power_176),(power_177,power_173),(power_112,power_110),(power_111,power_115)]

private def far_node_00001011101110 : UniformFarTree := .leaf (farRanges far_node_00001011101110_ranges)

private theorem far_node_00001011101110_valid : far_node_00001011101110.Valid rect_00001011101110 := farRanges_valid rect_00001011101110 far_node_00001011101110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011101111 : RayRectangle := (rect_0000101110111.half true true)

private def far_node_00001011101111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_145,power_15),(power_174,power_178),(power_179,power_175),(power_84,power_170),(power_171,power_87)]

private def far_node_00001011101111 : UniformFarTree := .leaf (farRanges far_node_00001011101111_ranges)

private theorem far_node_00001011101111_valid : far_node_00001011101111.Valid rect_00001011101111 := farRanges_valid rect_00001011101111 far_node_00001011101111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101110111 : UniformFarTree := .split true far_node_00001011101110 far_node_00001011101111

private theorem far_node_0000101110111_valid : far_node_0000101110111.Valid rect_0000101110111 := ⟨far_node_00001011101110_valid, far_node_00001011101111_valid⟩

private def far_node_000010111011 : UniformFarTree := .split false far_node_0000101110110 far_node_0000101110111

private theorem far_node_000010111011_valid : far_node_000010111011.Valid rect_000010111011 := ⟨far_node_0000101110110_valid, far_node_0000101110111_valid⟩

private def far_node_00001011101 : UniformFarTree := .split true far_node_000010111010 far_node_000010111011

private theorem far_node_00001011101_valid : far_node_00001011101.Valid rect_00001011101 := ⟨far_node_000010111010_valid, far_node_000010111011_valid⟩

private def far_node_0000101110 : UniformFarTree := .split false far_node_00001011100 far_node_00001011101

private theorem far_node_0000101110_valid : far_node_0000101110.Valid rect_0000101110 := ⟨far_node_00001011100_valid, far_node_00001011101_valid⟩

private def rect_0000101111 : RayRectangle := (rect_000010111.half true true)

private def rect_00001011110 : RayRectangle := (rect_0000101111.half false false)

private def rect_000010111100 : RayRectangle := (rect_00001011110.half true false)

private def rect_0000101111000 : RayRectangle := (rect_000010111100.half false false)

private def rect_00001011110000 : RayRectangle := (rect_0000101111000.half true false)

private def far_node_00001011110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_15,power_59),(power_76,power_174),(power_175,power_77),(power_168,power_154),(power_155,power_169)]

private def far_node_00001011110000 : UniformFarTree := .leaf (farRanges far_node_00001011110000_ranges)

private theorem far_node_00001011110000_valid : far_node_00001011110000.Valid rect_00001011110000 := farRanges_valid rect_00001011110000 far_node_00001011110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011110001 : RayRectangle := (rect_0000101111000.half true true)

private def far_node_00001011110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_59,power_23),(power_172,power_176),(power_177,power_173),(power_156,power_152),(power_153,power_157)]

private def far_node_00001011110001 : UniformFarTree := .leaf (farRanges far_node_00001011110001_ranges)

private theorem far_node_00001011110001_valid : far_node_00001011110001.Valid rect_00001011110001 := farRanges_valid rect_00001011110001 far_node_00001011110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101111000 : UniformFarTree := .split true far_node_00001011110000 far_node_00001011110001

private theorem far_node_0000101111000_valid : far_node_0000101111000.Valid rect_0000101111000 := ⟨far_node_00001011110000_valid, far_node_00001011110001_valid⟩

private def rect_0000101111001 : RayRectangle := (rect_000010111100.half false true)

private def rect_00001011110010 : RayRectangle := (rect_0000101111001.half true false)

private def far_node_00001011110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_15,power_59),(power_172,power_176),(power_177,power_173),(power_166,power_156),(power_157,power_167)]

private def far_node_00001011110010 : UniformFarTree := .leaf (farRanges far_node_00001011110010_ranges)

private theorem far_node_00001011110010_valid : far_node_00001011110010.Valid rect_00001011110010 := farRanges_valid rect_00001011110010 far_node_00001011110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001011110011 : RayRectangle := (rect_0000101111001.half true true)

private def far_node_00001011110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_59,power_23),(power_174,power_178),(power_179,power_175),(power_168,power_154),(power_155,power_169)]

private def far_node_00001011110011 : UniformFarTree := .leaf (farRanges far_node_00001011110011_ranges)

private theorem far_node_00001011110011_valid : far_node_00001011110011.Valid rect_00001011110011 := farRanges_valid rect_00001011110011 far_node_00001011110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000101111001 : UniformFarTree := .split true far_node_00001011110010 far_node_00001011110011

private theorem far_node_0000101111001_valid : far_node_0000101111001.Valid rect_0000101111001 := ⟨far_node_00001011110010_valid, far_node_00001011110011_valid⟩

private def far_node_000010111100 : UniformFarTree := .split false far_node_0000101111000 far_node_0000101111001

private theorem far_node_000010111100_valid : far_node_000010111100.Valid rect_000010111100 := ⟨far_node_0000101111000_valid, far_node_0000101111001_valid⟩

private def rect_000010111101 : RayRectangle := (rect_00001011110.half true true)

private def rect_0000101111010 : RayRectangle := (rect_000010111101.half false false)

private def power_180 : FarPower := ⟨(173/128:ℚ), ⟨⟨(8060092806829/5000000000000:ℚ), (16120205039227/10000000000000:ℚ)⟩, ⟨173, 128, 0⟩, ⟨8060092806829, 5000000000000, 0⟩, ⟨16120205039227, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_181 : FarPower := ⟨(83/128:ℚ), ⟨⟨(5032893578703/10000000000000:ℚ), (314556393719/625000000000:ℚ)⟩, ⟨83, 64, -1⟩, ⟨5032893578703, 5000000000000, -1⟩, ⟨314556393719, 312500000000, -1⟩⟩, by decide +kernel⟩

private def far_node_0000101111010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_23,power_3),(power_174,power_180),(power_181,power_175),(power_154,power_70),(power_71,power_155)]

private def far_node_0000101111010 : UniformFarTree := .leaf (farRanges far_node_0000101111010_ranges)

private theorem far_node_0000101111010_valid : far_node_0000101111010.Valid rect_0000101111010 := farRanges_valid rect_0000101111010 far_node_0000101111010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000101111011 : RayRectangle := (rect_000010111101.half false true)

private def power_182 : FarPower := ⟨(87/64:ℚ), ⟨⟨(16268122090009/10000000000000:ℚ), (16268142068907/10000000000000:ℚ)⟩, ⟨87, 64, 0⟩, ⟨16268122090009, 10000000000000, 0⟩, ⟨16268142068907, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_183 : FarPower := ⟨(41/64:ℚ), ⟨⟨(4937124925033/10000000000000:ℚ), (4937133719269/10000000000000:ℚ)⟩, ⟨41, 32, -1⟩, ⟨4937124925033, 2500000000000, -2⟩, ⟨4937133719269, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0000101111011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_23,power_3),(power_176,power_182),(power_183,power_177),(power_156,power_150),(power_151,power_157)]

private def far_node_0000101111011 : UniformFarTree := .leaf (farRanges far_node_0000101111011_ranges)

private theorem far_node_0000101111011_valid : far_node_0000101111011.Valid rect_0000101111011 := farRanges_valid rect_0000101111011 far_node_0000101111011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010111101 : UniformFarTree := .split false far_node_0000101111010 far_node_0000101111011

private theorem far_node_000010111101_valid : far_node_000010111101.Valid rect_000010111101 := ⟨far_node_0000101111010_valid, far_node_0000101111011_valid⟩

private def far_node_00001011110 : UniformFarTree := .split true far_node_000010111100 far_node_000010111101

private theorem far_node_00001011110_valid : far_node_00001011110.Valid rect_00001011110 := ⟨far_node_000010111100_valid, far_node_000010111101_valid⟩

private def rect_00001011111 : RayRectangle := (rect_0000101111.half false true)

private def rect_000010111110 : RayRectangle := (rect_00001011111.half true false)

private def rect_0000101111100 : RayRectangle := (rect_000010111110.half false false)

private def far_node_0000101111100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_15,power_23),(power_174,power_180),(power_181,power_175),(power_170,power_156),(power_157,power_171)]

private def far_node_0000101111100 : UniformFarTree := .leaf (farRanges far_node_0000101111100_ranges)

private theorem far_node_0000101111100_valid : far_node_0000101111100.Valid rect_0000101111100 := farRanges_valid rect_0000101111100 far_node_0000101111100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000101111101 : RayRectangle := (rect_000010111110.half false true)

private def far_node_0000101111101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_15,power_23),(power_176,power_182),(power_183,power_177),(power_110,power_168),(power_169,power_111)]

private def far_node_0000101111101 : UniformFarTree := .leaf (farRanges far_node_0000101111101_ranges)

private theorem far_node_0000101111101_valid : far_node_0000101111101.Valid rect_0000101111101 := farRanges_valid rect_0000101111101 far_node_0000101111101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010111110 : UniformFarTree := .split false far_node_0000101111100 far_node_0000101111101

private theorem far_node_000010111110_valid : far_node_000010111110.Valid rect_000010111110 := ⟨far_node_0000101111100_valid, far_node_0000101111101_valid⟩

private def rect_000010111111 : RayRectangle := (rect_00001011111.half true true)

private def rect_0000101111110 : RayRectangle := (rect_000010111111.half false false)

private def power_184 : FarPower := ⟨(175/128:ℚ), ⟨⟨(8208278371927/5000000000000:ℚ), (16416577281357/10000000000000:ℚ)⟩, ⟨175, 128, 0⟩, ⟨8208278371927, 5000000000000, 0⟩, ⟨16416577281357, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_185 : FarPower := ⟨(81/128:ℚ), ⟨⟨(4842037037767/10000000000000:ℚ), (4842045900277/10000000000000:ℚ)⟩, ⟨81, 64, -1⟩, ⟨4842037037767, 2500000000000, -2⟩, ⟨4842045900277, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0000101111110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_23,power_3),(power_178,power_184),(power_185,power_179),(power_168,power_152),(power_153,power_169)]

private def far_node_0000101111110 : UniformFarTree := .leaf (farRanges far_node_0000101111110_ranges)

private theorem far_node_0000101111110_valid : far_node_0000101111110.Valid rect_0000101111110 := farRanges_valid rect_0000101111110 far_node_0000101111110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000101111111 : RayRectangle := (rect_000010111111.half false true)

private def power_186 : FarPower := ⟨(11/8:ℚ), ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_187 : FarPower := ⟨(5/8:ℚ), ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0000101111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_23,power_3),(power_180,power_186),(power_187,power_181),(power_166,power_154),(power_155,power_167)]

private def far_node_0000101111111 : UniformFarTree := .leaf (farRanges far_node_0000101111111_ranges)

private theorem far_node_0000101111111_valid : far_node_0000101111111.Valid rect_0000101111111 := farRanges_valid rect_0000101111111 far_node_0000101111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000010111111 : UniformFarTree := .split false far_node_0000101111110 far_node_0000101111111

private theorem far_node_000010111111_valid : far_node_000010111111.Valid rect_000010111111 := ⟨far_node_0000101111110_valid, far_node_0000101111111_valid⟩

private def far_node_00001011111 : UniformFarTree := .split true far_node_000010111110 far_node_000010111111

private theorem far_node_00001011111_valid : far_node_00001011111.Valid rect_00001011111 := ⟨far_node_000010111110_valid, far_node_000010111111_valid⟩

private def far_node_0000101111 : UniformFarTree := .split false far_node_00001011110 far_node_00001011111

private theorem far_node_0000101111_valid : far_node_0000101111.Valid rect_0000101111 := ⟨far_node_00001011110_valid, far_node_00001011111_valid⟩

private def far_node_000010111 : UniformFarTree := .split true far_node_0000101110 far_node_0000101111

private theorem far_node_000010111_valid : far_node_000010111.Valid rect_000010111 := ⟨far_node_0000101110_valid, far_node_0000101111_valid⟩

private def far_node_00001011 : UniformFarTree := .split false far_node_000010110 far_node_000010111

private theorem far_node_00001011_valid : far_node_00001011.Valid rect_00001011 := ⟨far_node_000010110_valid, far_node_000010111_valid⟩

private def far_node_0000101 : UniformFarTree := .split true far_node_00001010 far_node_00001011

private theorem far_node_0000101_valid : far_node_0000101.Valid rect_0000101 := ⟨far_node_00001010_valid, far_node_00001011_valid⟩

private def far_node_000010 : UniformFarTree := .split false far_node_0000100 far_node_0000101

private theorem far_node_000010_valid : far_node_000010.Valid rect_000010 := ⟨far_node_0000100_valid, far_node_0000101_valid⟩

private def rect_000011 : RayRectangle := (rect_00001.half true true)

private def rect_0000110 : RayRectangle := (rect_000011.half false false)

private def rect_00001100 : RayRectangle := (rect_0000110.half true false)

private def rect_000011000 : RayRectangle := (rect_00001100.half false false)

private def rect_0000110000 : RayRectangle := (rect_000011000.half true false)

private def rect_00001100000 : RayRectangle := (rect_0000110000.half false false)

private def rect_000011000000 : RayRectangle := (rect_00001100000.half true false)

private def rect_0000110000000 : RayRectangle := (rect_000011000000.half false false)

private def far_node_0000110000000 : UniformFarTree := .excluded

private theorem far_node_0000110000000_valid : far_node_0000110000000.Valid rect_0000110000000 := by decide +kernel

private def rect_0000110000001 : RayRectangle := (rect_000011000000.half false true)

private def rect_00001100000010 : RayRectangle := (rect_0000110000001.half true false)

private def far_node_00001100000010 : UniformFarTree := .excluded

private theorem far_node_00001100000010_valid : far_node_00001100000010.Valid rect_00001100000010 := by decide +kernel

private def rect_00001100000011 : RayRectangle := (rect_0000110000001.half true true)

private def rect_000011000000110 : RayRectangle := (rect_00001100000011.half false false)

private def far_node_000011000000110 : UniformFarTree := .excluded

private theorem far_node_000011000000110_valid : far_node_000011000000110.Valid rect_000011000000110 := by decide +kernel

private def rect_000011000000111 : RayRectangle := (rect_00001100000011.half false true)

private def rect_0000110000001110 : RayRectangle := (rect_000011000000111.half true false)

private def far_node_0000110000001110 : UniformFarTree := .excluded

private theorem far_node_0000110000001110_valid : far_node_0000110000001110.Valid rect_0000110000001110 := by decide +kernel

private def rect_0000110000001111 : RayRectangle := (rect_000011000000111.half true true)

private def power_188 : FarPower := ⟨(35/256:ℚ), ⟨⟨(106723147273/2500000000000:ℚ), (213447993441/5000000000000:ℚ)⟩, ⟨35, 32, -3⟩, ⟨106723147273, 78125000000, -5⟩, ⟨213447993441, 156250000000, -5⟩⟩, by decide +kernel⟩

private def power_189 : FarPower := ⟨(9/64:ℚ), ⟨⟨(89277040289/2000000000000:ℚ), (446388704083/10000000000000:ℚ)⟩, ⟨9, 8, -3⟩, ⟨89277040289, 62500000000, -5⟩, ⟨446388704083, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_190 : FarPower := ⟨(255/256:ℚ), ⟨⟨(9938158117721/10000000000000:ℚ), (310567446041/312500000000:ℚ)⟩, ⟨255, 128, -1⟩, ⟨9938158117721, 5000000000000, -1⟩, ⟨310567446041, 156250000000, -1⟩⟩, by decide +kernel⟩

private def power_191 : FarPower := ⟨(257/256:ℚ), ⟨⟨(1257747899607/1250000000000:ℚ), (10061983353771/10000000000000:ℚ)⟩, ⟨257, 256, 0⟩, ⟨1257747899607, 1250000000000, 0⟩, ⟨10061983353771, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000110000001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_188,power_189),(power_188,power_189),(power_4,power_5),(power_6,power_7),(power_190,power_191),(power_190,power_191)]

private def far_node_0000110000001111 : UniformFarTree := .leaf (farRanges far_node_0000110000001111_ranges)

private theorem far_node_0000110000001111_valid : far_node_0000110000001111.Valid rect_0000110000001111 := farRanges_valid rect_0000110000001111 far_node_0000110000001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011000000111 : UniformFarTree := .split true far_node_0000110000001110 far_node_0000110000001111

private theorem far_node_000011000000111_valid : far_node_000011000000111.Valid rect_000011000000111 := ⟨far_node_0000110000001110_valid, far_node_0000110000001111_valid⟩

private def far_node_00001100000011 : UniformFarTree := .split false far_node_000011000000110 far_node_000011000000111

private theorem far_node_00001100000011_valid : far_node_00001100000011.Valid rect_00001100000011 := ⟨far_node_000011000000110_valid, far_node_000011000000111_valid⟩

private def far_node_0000110000001 : UniformFarTree := .split true far_node_00001100000010 far_node_00001100000011

private theorem far_node_0000110000001_valid : far_node_0000110000001.Valid rect_0000110000001 := ⟨far_node_00001100000010_valid, far_node_00001100000011_valid⟩

private def far_node_000011000000 : UniformFarTree := .split false far_node_0000110000000 far_node_0000110000001

private theorem far_node_000011000000_valid : far_node_000011000000.Valid rect_000011000000 := ⟨far_node_0000110000000_valid, far_node_0000110000001_valid⟩

private def rect_000011000001 : RayRectangle := (rect_00001100000.half true true)

private def rect_0000110000010 : RayRectangle := (rect_000011000001.half false false)

private def far_node_0000110000010 : UniformFarTree := .excluded

private theorem far_node_0000110000010_valid : far_node_0000110000010.Valid rect_0000110000010 := by decide +kernel

private def rect_0000110000011 : RayRectangle := (rect_000011000001.half false true)

private def rect_00001100000110 : RayRectangle := (rect_0000110000011.half true false)

private def rect_000011000001100 : RayRectangle := (rect_00001100000110.half false false)

private def far_node_000011000001100 : UniformFarTree := .excluded

private theorem far_node_000011000001100_valid : far_node_000011000001100.Valid rect_000011000001100 := by decide +kernel

private def rect_000011000001101 : RayRectangle := (rect_00001100000110.half false true)

private def rect_0000110000011010 : RayRectangle := (rect_000011000001101.half true false)

private def power_192 : FarPower := ⟨(37/256:ℚ), ⟨⟨(93239433173/2000000000000:ℚ), (466200772867/10000000000000:ℚ)⟩, ⟨37, 32, -3⟩, ⟨93239433173, 62500000000, -5⟩, ⟨466200772867, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_193 : FarPower := ⟨(1:ℚ), ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩, by decide +kernel⟩

private def power_194 : FarPower := ⟨(129/128:ℚ), ⟨⟨(5062053817577/5000000000000:ℚ), (5062053975153/5000000000000:ℚ)⟩, ⟨129, 128, 0⟩, ⟨5062053817577, 5000000000000, 0⟩, ⟨5062053975153, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_195 : FarPower := ⟨(127/128:ℚ), ⟨⟨(2469114484233/2500000000000:ℚ), (4938229123393/5000000000000:ℚ)⟩, ⟨127, 64, -1⟩, ⟨2469114484233, 1250000000000, -1⟩, ⟨4938229123393, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def far_node_0000110000011010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_188,power_189),(power_189,power_192),(power_36,power_37),(power_38,power_39),(power_193,power_194),(power_195,power_193)]

private def far_node_0000110000011010 : UniformFarTree := .leaf (farRanges far_node_0000110000011010_ranges)

private theorem far_node_0000110000011010_valid : far_node_0000110000011010.Valid rect_0000110000011010 := farRanges_valid rect_0000110000011010 far_node_0000110000011010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000110000011011 : RayRectangle := (rect_000011000001101.half true true)

private def far_node_0000110000011011 : UniformFarTree := .excluded

private theorem far_node_0000110000011011_valid : far_node_0000110000011011.Valid rect_0000110000011011 := by decide +kernel

private def far_node_000011000001101 : UniformFarTree := .split true far_node_0000110000011010 far_node_0000110000011011

private theorem far_node_000011000001101_valid : far_node_000011000001101.Valid rect_000011000001101 := ⟨far_node_0000110000011010_valid, far_node_0000110000011011_valid⟩

private def far_node_00001100000110 : UniformFarTree := .split false far_node_000011000001100 far_node_000011000001101

private theorem far_node_00001100000110_valid : far_node_00001100000110.Valid rect_00001100000110 := ⟨far_node_000011000001100_valid, far_node_000011000001101_valid⟩

private def rect_00001100000111 : RayRectangle := (rect_0000110000011.half true true)

private def far_node_00001100000111 : UniformFarTree := .excluded

private theorem far_node_00001100000111_valid : far_node_00001100000111.Valid rect_00001100000111 := by decide +kernel

private def far_node_0000110000011 : UniformFarTree := .split true far_node_00001100000110 far_node_00001100000111

private theorem far_node_0000110000011_valid : far_node_0000110000011.Valid rect_0000110000011 := ⟨far_node_00001100000110_valid, far_node_00001100000111_valid⟩

private def far_node_000011000001 : UniformFarTree := .split false far_node_0000110000010 far_node_0000110000011

private theorem far_node_000011000001_valid : far_node_000011000001.Valid rect_000011000001 := ⟨far_node_0000110000010_valid, far_node_0000110000011_valid⟩

private def far_node_00001100000 : UniformFarTree := .split true far_node_000011000000 far_node_000011000001

private theorem far_node_00001100000_valid : far_node_00001100000.Valid rect_00001100000 := ⟨far_node_000011000000_valid, far_node_000011000001_valid⟩

private def rect_00001100001 : RayRectangle := (rect_0000110000.half false true)

private def rect_000011000010 : RayRectangle := (rect_00001100001.half true false)

private def rect_0000110000100 : RayRectangle := (rect_000011000010.half false false)

private def rect_00001100001000 : RayRectangle := (rect_0000110000100.half true false)

private def rect_000011000010000 : RayRectangle := (rect_00001100001000.half false false)

private def far_node_000011000010000 : UniformFarTree := .excluded

private theorem far_node_000011000010000_valid : far_node_000011000010000.Valid rect_000011000010000 := by decide +kernel

private def rect_000011000010001 : RayRectangle := (rect_00001100001000.half false true)

private def rect_0000110000100010 : RayRectangle := (rect_000011000010001.half true false)

private def far_node_0000110000100010 : UniformFarTree := .excluded

private theorem far_node_0000110000100010_valid : far_node_0000110000100010.Valid rect_0000110000100010 := by decide +kernel

private def rect_0000110000100011 : RayRectangle := (rect_000011000010001.half true true)

private def power_196 : FarPower := ⟨(19/128:ℚ), ⟨⟨(97264974151/2000000000000:ℚ), (486328581609/10000000000000:ℚ)⟩, ⟨19, 16, -3⟩, ⟨97264974151, 62500000000, -5⟩, ⟨486328581609, 312500000000, -5⟩⟩, by decide +kernel⟩

private def power_197 : FarPower := ⟨(33/256:ℚ), ⟨⟨(38888060151/1000000000000:ℚ), (194441894139/5000000000000:ℚ)⟩, ⟨33, 32, -3⟩, ⟨38888060151, 31250000000, -5⟩, ⟨194441894139, 156250000000, -5⟩⟩, by decide +kernel⟩

private def power_198 : FarPower := ⟨(17/128:ℚ), ⟨⟨(407723085269/10000000000000:ℚ), (203863188879/5000000000000:ℚ)⟩, ⟨17, 16, -3⟩, ⟨407723085269, 312500000000, -5⟩, ⟨203863188879, 156250000000, -5⟩⟩, by decide +kernel⟩

private def power_199 : FarPower := ⟨(251/256:ℚ), ⟨⟨(1211526240339/1250000000000:ℚ), (9692210687411/10000000000000:ℚ)⟩, ⟨251, 128, -1⟩, ⟨1211526240339, 625000000000, -1⟩, ⟨9692210687411, 5000000000000, -1⟩⟩, by decide +kernel⟩

private def power_200 : FarPower := ⟨(253/256:ℚ), ⟨⟨(1962979937781/2000000000000:ℚ), (4907450075849/5000000000000:ℚ)⟩, ⟨253, 128, -1⟩, ⟨1962979937781, 1000000000000, -1⟩, ⟨4907450075849, 2500000000000, -1⟩⟩, by decide +kernel⟩

private def power_201 : FarPower := ⟨(259/256:ℚ), ⟨⟨(5093186543711/5000000000000:ℚ), (2037274712427/2000000000000:ℚ)⟩, ⟨259, 256, 0⟩, ⟨5093186543711, 5000000000000, 0⟩, ⟨2037274712427, 2000000000000, 0⟩⟩, by decide +kernel⟩

private def power_202 : FarPower := ⟨(261/256:ℚ), ⟨⟨(2577831532547/2500000000000:ℚ), (10311326927997/10000000000000:ℚ)⟩, ⟨261, 256, 0⟩, ⟨2577831532547, 2500000000000, 0⟩, ⟨10311326927997, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000110000100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_192,power_196),(power_197,power_198),(power_4,power_5),(power_6,power_7),(power_199,power_200),(power_201,power_202)]

private def far_node_0000110000100011 : UniformFarTree := .leaf (farRanges far_node_0000110000100011_ranges)

private theorem far_node_0000110000100011_valid : far_node_0000110000100011.Valid rect_0000110000100011 := farRanges_valid rect_0000110000100011 far_node_0000110000100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011000010001 : UniformFarTree := .split true far_node_0000110000100010 far_node_0000110000100011

private theorem far_node_000011000010001_valid : far_node_000011000010001.Valid rect_000011000010001 := ⟨far_node_0000110000100010_valid, far_node_0000110000100011_valid⟩

private def far_node_00001100001000 : UniformFarTree := .split false far_node_000011000010000 far_node_000011000010001

private theorem far_node_00001100001000_valid : far_node_00001100001000.Valid rect_00001100001000 := ⟨far_node_000011000010000_valid, far_node_000011000010001_valid⟩

private def rect_00001100001001 : RayRectangle := (rect_0000110000100.half true true)

private def rect_000011000010010 : RayRectangle := (rect_00001100001001.half false false)

private def rect_0000110000100100 : RayRectangle := (rect_000011000010010.half true false)

private def far_node_0000110000100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_189,power_192),(power_198,power_188),(power_4,power_5),(power_6,power_7),(power_200,power_190),(power_191,power_201)]

private def far_node_0000110000100100 : UniformFarTree := .leaf (farRanges far_node_0000110000100100_ranges)

private theorem far_node_0000110000100100_valid : far_node_0000110000100100.Valid rect_0000110000100100 := farRanges_valid rect_0000110000100100 far_node_0000110000100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000110000100101 : RayRectangle := (rect_000011000010010.half true true)

private def far_node_0000110000100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_189,power_192),(power_188,power_189),(power_36,power_37),(power_38,power_39),(power_195,power_193),(power_193,power_194)]

private def far_node_0000110000100101 : UniformFarTree := .leaf (farRanges far_node_0000110000100101_ranges)

private theorem far_node_0000110000100101_valid : far_node_0000110000100101.Valid rect_0000110000100101 := farRanges_valid rect_0000110000100101 far_node_0000110000100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011000010010 : UniformFarTree := .split true far_node_0000110000100100 far_node_0000110000100101

private theorem far_node_000011000010010_valid : far_node_000011000010010.Valid rect_000011000010010 := ⟨far_node_0000110000100100_valid, far_node_0000110000100101_valid⟩

private def rect_000011000010011 : RayRectangle := (rect_00001100001001.half false true)

private def rect_0000110000100110 : RayRectangle := (rect_000011000010011.half true false)

private def power_203 : FarPower := ⟨(63/64:ℚ), ⟨⟨(152398181347/156250000000:ℚ), (1219185527577/1250000000000:ℚ)⟩, ⟨63, 32, -1⟩, ⟨152398181347, 78125000000, -1⟩, ⟨1219185527577, 625000000000, -1⟩⟩, by decide +kernel⟩

private def power_204 : FarPower := ⟨(65/64:ℚ), ⟨⟨(10248779327431/10000000000000:ℚ), (1024877996303/1000000000000:ℚ)⟩, ⟨65, 64, 0⟩, ⟨10248779327431, 10000000000000, 0⟩, ⟨1024877996303, 1000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000110000100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_192,power_196),(power_198,power_188),(power_36,power_37),(power_38,power_39),(power_203,power_195),(power_194,power_204)]

private def far_node_0000110000100110 : UniformFarTree := .leaf (farRanges far_node_0000110000100110_ranges)

private theorem far_node_0000110000100110_valid : far_node_0000110000100110.Valid rect_0000110000100110 := farRanges_valid rect_0000110000100110 far_node_0000110000100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000110000100111 : RayRectangle := (rect_000011000010011.half true true)

private def far_node_0000110000100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_192,power_196),(power_188,power_189),(power_5,power_44),(power_45,power_6),(power_200,power_190),(power_191,power_201)]

private def far_node_0000110000100111 : UniformFarTree := .leaf (farRanges far_node_0000110000100111_ranges)

private theorem far_node_0000110000100111_valid : far_node_0000110000100111.Valid rect_0000110000100111 := farRanges_valid rect_0000110000100111 far_node_0000110000100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011000010011 : UniformFarTree := .split true far_node_0000110000100110 far_node_0000110000100111

private theorem far_node_000011000010011_valid : far_node_000011000010011.Valid rect_000011000010011 := ⟨far_node_0000110000100110_valid, far_node_0000110000100111_valid⟩

private def far_node_00001100001001 : UniformFarTree := .split false far_node_000011000010010 far_node_000011000010011

private theorem far_node_00001100001001_valid : far_node_00001100001001.Valid rect_00001100001001 := ⟨far_node_000011000010010_valid, far_node_000011000010011_valid⟩

private def far_node_0000110000100 : UniformFarTree := .split true far_node_00001100001000 far_node_00001100001001

private theorem far_node_0000110000100_valid : far_node_0000110000100.Valid rect_0000110000100 := ⟨far_node_00001100001000_valid, far_node_00001100001001_valid⟩

private def rect_0000110000101 : RayRectangle := (rect_000011000010.half false true)

private def rect_00001100001010 : RayRectangle := (rect_0000110000101.half true false)

private def rect_000011000010100 : RayRectangle := (rect_00001100001010.half false false)

private def rect_0000110000101000 : RayRectangle := (rect_000011000010100.half true false)

private def far_node_0000110000101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_196,power_0),(power_3,power_197),(power_4,power_5),(power_6,power_7),(power_9,power_199),(power_202,power_10)]

private def far_node_0000110000101000 : UniformFarTree := .leaf (farRanges far_node_0000110000101000_ranges)

private theorem far_node_0000110000101000_valid : far_node_0000110000101000.Valid rect_0000110000101000 := farRanges_valid rect_0000110000101000 far_node_0000110000101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000110000101001 : RayRectangle := (rect_000011000010100.half true true)

private def power_205 : FarPower := ⟨(125/128:ℚ), ⟨⟨(4815539436803/5000000000000:ℚ), (1203884973409/1250000000000:ℚ)⟩, ⟨125, 64, -1⟩, ⟨4815539436803, 2500000000000, -1⟩, ⟨1203884973409, 625000000000, -1⟩⟩, by decide +kernel⟩

private def power_206 : FarPower := ⟨(131/128:ℚ), ⟨⟨(10374013271919/10000000000000:ℚ), (10374014233263/10000000000000:ℚ)⟩, ⟨131, 128, 0⟩, ⟨10374013271919, 10000000000000, 0⟩, ⟨10374014233263, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def far_node_0000110000101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_196,power_0),(power_197,power_198),(power_36,power_37),(power_38,power_39),(power_205,power_203),(power_204,power_206)]

private def far_node_0000110000101001 : UniformFarTree := .leaf (farRanges far_node_0000110000101001_ranges)

private theorem far_node_0000110000101001_valid : far_node_0000110000101001.Valid rect_0000110000101001 := farRanges_valid rect_0000110000101001 far_node_0000110000101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011000010100 : UniformFarTree := .split true far_node_0000110000101000 far_node_0000110000101001

private theorem far_node_000011000010100_valid : far_node_000011000010100.Valid rect_000011000010100 := ⟨far_node_0000110000101000_valid, far_node_0000110000101001_valid⟩

private def rect_000011000010101 : RayRectangle := (rect_00001100001010.half false true)

private def rect_0000110000101010 : RayRectangle := (rect_000011000010101.half true false)

private def far_node_0000110000101010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_3,power_197),(power_36,power_37),(power_38,power_39),(power_41,power_205),(power_206,power_42)]

private def far_node_0000110000101010 : UniformFarTree := .leaf (farRanges far_node_0000110000101010_ranges)

private theorem far_node_0000110000101010_valid : far_node_0000110000101010.Valid rect_0000110000101010 := farRanges_valid rect_0000110000101010 far_node_0000110000101010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000110000101011 : RayRectangle := (rect_000011000010101.half true true)

private def far_node_0000110000101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_197,power_198),(power_5,power_44),(power_45,power_6),(power_9,power_199),(power_202,power_10)]

private def far_node_0000110000101011 : UniformFarTree := .leaf (farRanges far_node_0000110000101011_ranges)

private theorem far_node_0000110000101011_valid : far_node_0000110000101011.Valid rect_0000110000101011 := farRanges_valid rect_0000110000101011 far_node_0000110000101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011000010101 : UniformFarTree := .split true far_node_0000110000101010 far_node_0000110000101011

private theorem far_node_000011000010101_valid : far_node_000011000010101.Valid rect_000011000010101 := ⟨far_node_0000110000101010_valid, far_node_0000110000101011_valid⟩

private def far_node_00001100001010 : UniformFarTree := .split false far_node_000011000010100 far_node_000011000010101

private theorem far_node_00001100001010_valid : far_node_00001100001010.Valid rect_00001100001010 := ⟨far_node_000011000010100_valid, far_node_000011000010101_valid⟩

private def rect_00001100001011 : RayRectangle := (rect_0000110000101.half true true)

private def rect_000011000010110 : RayRectangle := (rect_00001100001011.half false false)

private def far_node_000011000010110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_196,power_0),(power_198,power_189),(power_5,power_52),(power_53,power_6),(power_199,power_195),(power_194,power_202)]

private def far_node_000011000010110 : UniformFarTree := .leaf (farRanges far_node_000011000010110_ranges)

private theorem far_node_000011000010110_valid : far_node_000011000010110.Valid rect_000011000010110 := farRanges_valid rect_000011000010110 far_node_000011000010110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011000010111 : RayRectangle := (rect_00001100001011.half false true)

private def far_node_000011000010111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_198,power_189),(power_37,power_54),(power_55,power_38),(power_205,power_200),(power_201,power_206)]

private def far_node_000011000010111 : UniformFarTree := .leaf (farRanges far_node_000011000010111_ranges)

private theorem far_node_000011000010111_valid : far_node_000011000010111.Valid rect_000011000010111 := farRanges_valid rect_000011000010111 far_node_000011000010111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100001011 : UniformFarTree := .split false far_node_000011000010110 far_node_000011000010111

private theorem far_node_00001100001011_valid : far_node_00001100001011.Valid rect_00001100001011 := ⟨far_node_000011000010110_valid, far_node_000011000010111_valid⟩

private def far_node_0000110000101 : UniformFarTree := .split true far_node_00001100001010 far_node_00001100001011

private theorem far_node_0000110000101_valid : far_node_0000110000101.Valid rect_0000110000101 := ⟨far_node_00001100001010_valid, far_node_00001100001011_valid⟩

private def far_node_000011000010 : UniformFarTree := .split false far_node_0000110000100 far_node_0000110000101

private theorem far_node_000011000010_valid : far_node_000011000010.Valid rect_000011000010 := ⟨far_node_0000110000100_valid, far_node_0000110000101_valid⟩

private def rect_000011000011 : RayRectangle := (rect_00001100001.half true true)

private def rect_0000110000110 : RayRectangle := (rect_000011000011.half false false)

private def rect_00001100001100 : RayRectangle := (rect_0000110000110.half true false)

private def rect_000011000011000 : RayRectangle := (rect_00001100001100.half false false)

private def far_node_000011000011000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_189,power_192),(power_189,power_196),(power_5,power_52),(power_53,power_6),(power_190,power_194),(power_195,power_191)]

private def far_node_000011000011000 : UniformFarTree := .leaf (farRanges far_node_000011000011000_ranges)

private theorem far_node_000011000011000_valid : far_node_000011000011000.Valid rect_000011000011000 := farRanges_valid rect_000011000011000 far_node_000011000011000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011000011001 : RayRectangle := (rect_00001100001100.half false true)

private def far_node_000011000011001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_192,power_196),(power_189,power_196),(power_37,power_54),(power_55,power_38),(power_195,power_191),(power_190,power_194)]

private def far_node_000011000011001 : UniformFarTree := .leaf (farRanges far_node_000011000011001_ranges)

private theorem far_node_000011000011001_valid : far_node_000011000011001.Valid rect_000011000011001 := farRanges_valid rect_000011000011001 far_node_000011000011001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100001100 : UniformFarTree := .split false far_node_000011000011000 far_node_000011000011001

private theorem far_node_00001100001100_valid : far_node_00001100001100.Valid rect_00001100001100 := ⟨far_node_000011000011000_valid, far_node_000011000011001_valid⟩

private def rect_00001100001101 : RayRectangle := (rect_0000110000110.half true true)

private def rect_000011000011010 : RayRectangle := (rect_00001100001101.half false false)

private def far_node_000011000011010 : UniformFarTree := .excluded

private theorem far_node_000011000011010_valid : far_node_000011000011010.Valid rect_000011000011010 := by decide +kernel

private def rect_000011000011011 : RayRectangle := (rect_00001100001101.half false true)

private def far_node_000011000011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_192,power_196),(power_196,power_1),(power_52,power_74),(power_75,power_53),(power_193,power_201),(power_200,power_193)]

private def far_node_000011000011011 : UniformFarTree := .leaf (farRanges far_node_000011000011011_ranges)

private theorem far_node_000011000011011_valid : far_node_000011000011011.Valid rect_000011000011011 := farRanges_valid rect_000011000011011 far_node_000011000011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100001101 : UniformFarTree := .split false far_node_000011000011010 far_node_000011000011011

private theorem far_node_00001100001101_valid : far_node_00001100001101.Valid rect_00001100001101 := ⟨far_node_000011000011010_valid, far_node_000011000011011_valid⟩

private def far_node_0000110000110 : UniformFarTree := .split true far_node_00001100001100 far_node_00001100001101

private theorem far_node_0000110000110_valid : far_node_0000110000110.Valid rect_0000110000110 := ⟨far_node_00001100001100_valid, far_node_00001100001101_valid⟩

private def rect_0000110000111 : RayRectangle := (rect_000011000011.half false true)

private def rect_00001100001110 : RayRectangle := (rect_0000110000111.half true false)

private def rect_000011000011100 : RayRectangle := (rect_00001100001110.half false false)

private def far_node_000011000011100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_196,power_0),(power_189,power_196),(power_44,power_72),(power_73,power_45),(power_200,power_193),(power_193,power_201)]

private def far_node_000011000011100 : UniformFarTree := .leaf (farRanges far_node_000011000011100_ranges)

private theorem far_node_000011000011100_valid : far_node_000011000011100.Valid rect_000011000011100 := farRanges_valid rect_000011000011100 far_node_000011000011100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011000011101 : RayRectangle := (rect_00001100001110.half false true)

private def far_node_000011000011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_0,power_1),(power_189,power_196),(power_52,power_74),(power_75,power_53),(power_203,power_190),(power_191,power_204)]

private def far_node_000011000011101 : UniformFarTree := .leaf (farRanges far_node_000011000011101_ranges)

private theorem far_node_000011000011101_valid : far_node_000011000011101.Valid rect_000011000011101 := farRanges_valid rect_000011000011101 far_node_000011000011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100001110 : UniformFarTree := .split false far_node_000011000011100 far_node_000011000011101

private theorem far_node_00001100001110_valid : far_node_00001100001110.Valid rect_00001100001110 := ⟨far_node_000011000011100_valid, far_node_000011000011101_valid⟩

private def rect_00001100001111 : RayRectangle := (rect_0000110000111.half true true)

private def far_node_00001100001111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_196,power_1),(power_196,power_1),(power_54,power_76),(power_77,power_55),(power_195,power_194),(power_195,power_194)]

private def far_node_00001100001111 : UniformFarTree := .leaf (farRanges far_node_00001100001111_ranges)

private theorem far_node_00001100001111_valid : far_node_00001100001111.Valid rect_00001100001111 := farRanges_valid rect_00001100001111 far_node_00001100001111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110000111 : UniformFarTree := .split true far_node_00001100001110 far_node_00001100001111

private theorem far_node_0000110000111_valid : far_node_0000110000111.Valid rect_0000110000111 := ⟨far_node_00001100001110_valid, far_node_00001100001111_valid⟩

private def far_node_000011000011 : UniformFarTree := .split false far_node_0000110000110 far_node_0000110000111

private theorem far_node_000011000011_valid : far_node_000011000011.Valid rect_000011000011 := ⟨far_node_0000110000110_valid, far_node_0000110000111_valid⟩

private def far_node_00001100001 : UniformFarTree := .split true far_node_000011000010 far_node_000011000011

private theorem far_node_00001100001_valid : far_node_00001100001.Valid rect_00001100001 := ⟨far_node_000011000010_valid, far_node_000011000011_valid⟩

private def far_node_0000110000 : UniformFarTree := .split false far_node_00001100000 far_node_00001100001

private theorem far_node_0000110000_valid : far_node_0000110000.Valid rect_0000110000 := ⟨far_node_00001100000_valid, far_node_00001100001_valid⟩

private def rect_0000110001 : RayRectangle := (rect_000011000.half true true)

private def rect_00001100010 : RayRectangle := (rect_0000110001.half false false)

private def far_node_00001100010 : UniformFarTree := .excluded

private theorem far_node_00001100010_valid : far_node_00001100010.Valid rect_00001100010 := by decide +kernel

private def rect_00001100011 : RayRectangle := (rect_0000110001.half false true)

private def rect_000011000110 : RayRectangle := (rect_00001100011.half true false)

private def rect_0000110001100 : RayRectangle := (rect_000011000110.half false false)

private def far_node_0000110001100 : UniformFarTree := .excluded

private theorem far_node_0000110001100_valid : far_node_0000110001100.Valid rect_0000110001100 := by decide +kernel

private def rect_0000110001101 : RayRectangle := (rect_000011000110.half false true)

private def rect_00001100011010 : RayRectangle := (rect_0000110001101.half true false)

private def far_node_00001100011010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_196,power_1),(power_1,power_29),(power_74,power_172),(power_173,power_75),(power_193,power_204),(power_203,power_193)]

private def far_node_00001100011010 : UniformFarTree := .leaf (farRanges far_node_00001100011010_ranges)

private theorem far_node_00001100011010_valid : far_node_00001100011010.Valid rect_00001100011010 := farRanges_valid rect_00001100011010 far_node_00001100011010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100011011 : RayRectangle := (rect_0000110001101.half true true)

private def far_node_00001100011011 : UniformFarTree := .excluded

private theorem far_node_00001100011011_valid : far_node_00001100011011.Valid rect_00001100011011 := by decide +kernel

private def far_node_0000110001101 : UniformFarTree := .split true far_node_00001100011010 far_node_00001100011011

private theorem far_node_0000110001101_valid : far_node_0000110001101.Valid rect_0000110001101 := ⟨far_node_00001100011010_valid, far_node_00001100011011_valid⟩

private def far_node_000011000110 : UniformFarTree := .split false far_node_0000110001100 far_node_0000110001101

private theorem far_node_000011000110_valid : far_node_000011000110.Valid rect_000011000110 := ⟨far_node_0000110001100_valid, far_node_0000110001101_valid⟩

private def rect_000011000111 : RayRectangle := (rect_00001100011.half true true)

private def far_node_000011000111 : UniformFarTree := .excluded

private theorem far_node_000011000111_valid : far_node_000011000111.Valid rect_000011000111 := by decide +kernel

private def far_node_00001100011 : UniformFarTree := .split true far_node_000011000110 far_node_000011000111

private theorem far_node_00001100011_valid : far_node_00001100011.Valid rect_00001100011 := ⟨far_node_000011000110_valid, far_node_000011000111_valid⟩

private def far_node_0000110001 : UniformFarTree := .split false far_node_00001100010 far_node_00001100011

private theorem far_node_0000110001_valid : far_node_0000110001.Valid rect_0000110001 := ⟨far_node_00001100010_valid, far_node_00001100011_valid⟩

private def far_node_000011000 : UniformFarTree := .split true far_node_0000110000 far_node_0000110001

private theorem far_node_000011000_valid : far_node_000011000.Valid rect_000011000 := ⟨far_node_0000110000_valid, far_node_0000110001_valid⟩

private def rect_000011001 : RayRectangle := (rect_00001100.half false true)

private def rect_0000110010 : RayRectangle := (rect_000011001.half true false)

private def rect_00001100100 : RayRectangle := (rect_0000110010.half false false)

private def rect_000011001000 : RayRectangle := (rect_00001100100.half true false)

private def rect_0000110010000 : RayRectangle := (rect_000011001000.half false false)

private def rect_00001100100000 : RayRectangle := (rect_0000110010000.half true false)

private def rect_000011001000000 : RayRectangle := (rect_00001100100000.half false false)

private def far_node_000011001000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_28),(power_3,power_198),(power_5,power_52),(power_53,power_6),(power_8,power_205),(power_206,power_11)]

private def far_node_000011001000000 : UniformFarTree := .leaf (farRanges far_node_000011001000000_ranges)

private theorem far_node_000011001000000_valid : far_node_000011001000000.Valid rect_000011001000000 := farRanges_valid rect_000011001000000 far_node_000011001000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011001000001 : RayRectangle := (rect_00001100100000.half false true)

private def far_node_000011001000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_28,power_29),(power_3,power_198),(power_37,power_54),(power_55,power_38),(power_40,power_9),(power_10,power_43)]

private def far_node_000011001000001 : UniformFarTree := .leaf (farRanges far_node_000011001000001_ranges)

private theorem far_node_000011001000001_valid : far_node_000011001000001.Valid rect_000011001000001 := farRanges_valid rect_000011001000001 far_node_000011001000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100100000 : UniformFarTree := .split false far_node_000011001000000 far_node_000011001000001

private theorem far_node_00001100100000_valid : far_node_00001100100000.Valid rect_00001100100000 := ⟨far_node_000011001000000_valid, far_node_000011001000001_valid⟩

private def rect_00001100100001 : RayRectangle := (rect_0000110010000.half true true)

private def rect_000011001000010 : RayRectangle := (rect_00001100100001.half false false)

private def far_node_000011001000010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_28),(power_198,power_189),(power_44,power_72),(power_73,power_45),(power_9,power_203),(power_204,power_10)]

private def far_node_000011001000010 : UniformFarTree := .leaf (farRanges far_node_000011001000010_ranges)

private theorem far_node_000011001000010_valid : far_node_000011001000010.Valid rect_000011001000010 := farRanges_valid rect_000011001000010 far_node_000011001000010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011001000011 : RayRectangle := (rect_00001100100001.half false true)

private def far_node_000011001000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_28,power_29),(power_198,power_189),(power_52,power_74),(power_75,power_53),(power_41,power_199),(power_202,power_42)]

private def far_node_000011001000011 : UniformFarTree := .leaf (farRanges far_node_000011001000011_ranges)

private theorem far_node_000011001000011_valid : far_node_000011001000011.Valid rect_000011001000011 := farRanges_valid rect_000011001000011 far_node_000011001000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100100001 : UniformFarTree := .split false far_node_000011001000010 far_node_000011001000011

private theorem far_node_00001100100001_valid : far_node_00001100100001.Valid rect_00001100100001 := ⟨far_node_000011001000010_valid, far_node_000011001000011_valid⟩

private def far_node_0000110010000 : UniformFarTree := .split true far_node_00001100100000 far_node_00001100100001

private theorem far_node_0000110010000_valid : far_node_0000110010000.Valid rect_0000110010000 := ⟨far_node_00001100100000_valid, far_node_00001100100001_valid⟩

private def rect_0000110010001 : RayRectangle := (rect_000011001000.half false true)

private def rect_00001100100010 : RayRectangle := (rect_0000110010001.half true false)

private def rect_000011001000100 : RayRectangle := (rect_00001100100010.half false false)

private def far_node_000011001000100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_20),(power_3,power_198),(power_44,power_72),(power_73,power_45),(power_33,power_41),(power_42,power_34)]

private def far_node_000011001000100 : UniformFarTree := .leaf (farRanges far_node_000011001000100_ranges)

private theorem far_node_000011001000100_valid : far_node_000011001000100.Valid rect_000011001000100 := farRanges_valid rect_000011001000100 far_node_000011001000100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011001000101 : RayRectangle := (rect_00001100100010.half false true)

private def far_node_000011001000101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_20,power_21),(power_3,power_198),(power_52,power_74),(power_75,power_53),(power_46,power_8),(power_11,power_47)]

private def far_node_000011001000101 : UniformFarTree := .leaf (farRanges far_node_000011001000101_ranges)

private theorem far_node_000011001000101_valid : far_node_000011001000101.Valid rect_000011001000101 := farRanges_valid rect_000011001000101 far_node_000011001000101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001100100010 : UniformFarTree := .split false far_node_000011001000100 far_node_000011001000101

private theorem far_node_00001100100010_valid : far_node_00001100100010.Valid rect_00001100100010 := ⟨far_node_000011001000100_valid, far_node_000011001000101_valid⟩

private def rect_00001100100011 : RayRectangle := (rect_0000110010001.half true true)

private def far_node_00001100100011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_21),(power_198,power_189),(power_54,power_76),(power_77,power_55),(power_40,power_205),(power_206,power_43)]

private def far_node_00001100100011 : UniformFarTree := .leaf (farRanges far_node_00001100100011_ranges)

private theorem far_node_00001100100011_valid : far_node_00001100100011.Valid rect_00001100100011 := farRanges_valid rect_00001100100011 far_node_00001100100011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010001 : UniformFarTree := .split true far_node_00001100100010 far_node_00001100100011

private theorem far_node_0000110010001_valid : far_node_0000110010001.Valid rect_0000110010001 := ⟨far_node_00001100100010_valid, far_node_00001100100011_valid⟩

private def far_node_000011001000 : UniformFarTree := .split false far_node_0000110010000 far_node_0000110010001

private theorem far_node_000011001000_valid : far_node_000011001000.Valid rect_000011001000 := ⟨far_node_0000110010000_valid, far_node_0000110010001_valid⟩

private def rect_000011001001 : RayRectangle := (rect_00001100100.half true true)

private def rect_0000110010010 : RayRectangle := (rect_000011001001.half false false)

private def rect_00001100100100 : RayRectangle := (rect_0000110010010.half true false)

private def far_node_00001100100100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_29),(power_189,power_196),(power_54,power_76),(power_77,power_55),(power_205,power_195),(power_194,power_206)]

private def far_node_00001100100100 : UniformFarTree := .leaf (farRanges far_node_00001100100100_ranges)

private theorem far_node_00001100100100_valid : far_node_00001100100100.Valid rect_00001100100100 := farRanges_valid rect_00001100100100 far_node_00001100100100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100100101 : RayRectangle := (rect_0000110010010.half true true)

private def far_node_00001100100101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_29),(power_196,power_1),(power_74,power_172),(power_173,power_75),(power_203,power_193),(power_193,power_204)]

private def far_node_00001100100101 : UniformFarTree := .leaf (farRanges far_node_00001100100101_ranges)

private theorem far_node_00001100100101_valid : far_node_00001100100101.Valid rect_00001100100101 := farRanges_valid rect_00001100100101 far_node_00001100100101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010010 : UniformFarTree := .split true far_node_00001100100100 far_node_00001100100101

private theorem far_node_0000110010010_valid : far_node_0000110010010.Valid rect_0000110010010 := ⟨far_node_00001100100100_valid, far_node_00001100100101_valid⟩

private def rect_0000110010011 : RayRectangle := (rect_000011001001.half false true)

private def rect_00001100100110 : RayRectangle := (rect_0000110010011.half true false)

private def far_node_00001100100110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_21),(power_189,power_196),(power_74,power_172),(power_173,power_75),(power_41,power_203),(power_204,power_42)]

private def far_node_00001100100110 : UniformFarTree := .leaf (farRanges far_node_00001100100110_ranges)

private theorem far_node_00001100100110_valid : far_node_00001100100110.Valid rect_00001100100110 := farRanges_valid rect_00001100100110 far_node_00001100100110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100100111 : RayRectangle := (rect_0000110010011.half true true)

private def far_node_00001100100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_21),(power_196,power_1),(power_76,power_174),(power_175,power_77),(power_205,power_195),(power_194,power_206)]

private def far_node_00001100100111 : UniformFarTree := .leaf (farRanges far_node_00001100100111_ranges)

private theorem far_node_00001100100111_valid : far_node_00001100100111.Valid rect_00001100100111 := farRanges_valid rect_00001100100111 far_node_00001100100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010011 : UniformFarTree := .split true far_node_00001100100110 far_node_00001100100111

private theorem far_node_0000110010011_valid : far_node_0000110010011.Valid rect_0000110010011 := ⟨far_node_00001100100110_valid, far_node_00001100100111_valid⟩

private def far_node_000011001001 : UniformFarTree := .split false far_node_0000110010010 far_node_0000110010011

private theorem far_node_000011001001_valid : far_node_000011001001.Valid rect_000011001001 := ⟨far_node_0000110010010_valid, far_node_0000110010011_valid⟩

private def far_node_00001100100 : UniformFarTree := .split true far_node_000011001000 far_node_000011001001

private theorem far_node_00001100100_valid : far_node_00001100100.Valid rect_00001100100 := ⟨far_node_000011001000_valid, far_node_000011001001_valid⟩

private def rect_00001100101 : RayRectangle := (rect_0000110010.half false true)

private def rect_000011001010 : RayRectangle := (rect_00001100101.half true false)

private def rect_0000110010100 : RayRectangle := (rect_000011001010.half false false)

private def rect_00001100101000 : RayRectangle := (rect_0000110010100.half true false)

private def far_node_00001100101000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_3,power_198),(power_54,power_76),(power_77,power_55),(power_48,power_40),(power_43,power_49)]

private def far_node_00001100101000 : UniformFarTree := .leaf (farRanges far_node_00001100101000_ranges)

private theorem far_node_00001100101000_valid : far_node_00001100101000.Valid rect_00001100101000 := farRanges_valid rect_00001100101000 far_node_00001100101000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100101001 : RayRectangle := (rect_0000110010100.half true true)

private def far_node_00001100101001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_198,power_189),(power_74,power_172),(power_173,power_75),(power_46,power_41),(power_42,power_47)]

private def far_node_00001100101001 : UniformFarTree := .leaf (farRanges far_node_00001100101001_ranges)

private theorem far_node_00001100101001_valid : far_node_00001100101001.Valid rect_00001100101001 := farRanges_valid rect_00001100101001 far_node_00001100101001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010100 : UniformFarTree := .split true far_node_00001100101000 far_node_00001100101001

private theorem far_node_0000110010100_valid : far_node_0000110010100.Valid rect_0000110010100 := ⟨far_node_00001100101000_valid, far_node_00001100101001_valid⟩

private def rect_0000110010101 : RayRectangle := (rect_000011001010.half false true)

private def rect_00001100101010 : RayRectangle := (rect_0000110010101.half true false)

private def far_node_00001100101010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_3,power_198),(power_74,power_172),(power_173,power_75),(power_50,power_46),(power_47,power_51)]

private def far_node_00001100101010 : UniformFarTree := .leaf (farRanges far_node_00001100101010_ranges)

private theorem far_node_00001100101010_valid : far_node_00001100101010.Valid rect_00001100101010 := farRanges_valid rect_00001100101010 far_node_00001100101010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100101011 : RayRectangle := (rect_0000110010101.half true true)

private def far_node_00001100101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_198,power_189),(power_76,power_174),(power_175,power_77),(power_48,power_40),(power_43,power_49)]

private def far_node_00001100101011 : UniformFarTree := .leaf (farRanges far_node_00001100101011_ranges)

private theorem far_node_00001100101011_valid : far_node_00001100101011.Valid rect_00001100101011 := farRanges_valid rect_00001100101011 far_node_00001100101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010101 : UniformFarTree := .split true far_node_00001100101010 far_node_00001100101011

private theorem far_node_0000110010101_valid : far_node_0000110010101.Valid rect_0000110010101 := ⟨far_node_00001100101010_valid, far_node_00001100101011_valid⟩

private def far_node_000011001010 : UniformFarTree := .split false far_node_0000110010100 far_node_0000110010101

private theorem far_node_000011001010_valid : far_node_000011001010.Valid rect_000011001010 := ⟨far_node_0000110010100_valid, far_node_0000110010101_valid⟩

private def rect_000011001011 : RayRectangle := (rect_00001100101.half true true)

private def rect_0000110010110 : RayRectangle := (rect_000011001011.half false false)

private def rect_00001100101100 : RayRectangle := (rect_0000110010110.half true false)

private def far_node_00001100101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_189,power_196),(power_76,power_174),(power_175,power_77),(power_40,power_205),(power_206,power_43)]

private def far_node_00001100101100 : UniformFarTree := .leaf (farRanges far_node_00001100101100_ranges)

private theorem far_node_00001100101100_valid : far_node_00001100101100.Valid rect_00001100101100 := farRanges_valid rect_00001100101100 far_node_00001100101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100101101 : RayRectangle := (rect_0000110010110.half true true)

private def far_node_00001100101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_196,power_1),(power_172,power_176),(power_177,power_173),(power_41,power_203),(power_204,power_42)]

private def far_node_00001100101101 : UniformFarTree := .leaf (farRanges far_node_00001100101101_ranges)

private theorem far_node_00001100101101_valid : far_node_00001100101101.Valid rect_00001100101101 := farRanges_valid rect_00001100101101 far_node_00001100101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010110 : UniformFarTree := .split true far_node_00001100101100 far_node_00001100101101

private theorem far_node_0000110010110_valid : far_node_0000110010110.Valid rect_0000110010110 := ⟨far_node_00001100101100_valid, far_node_00001100101101_valid⟩

private def rect_0000110010111 : RayRectangle := (rect_000011001011.half false true)

private def rect_00001100101110 : RayRectangle := (rect_0000110010111.half true false)

private def far_node_00001100101110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_189,power_196),(power_172,power_176),(power_177,power_173),(power_46,power_41),(power_42,power_47)]

private def far_node_00001100101110 : UniformFarTree := .leaf (farRanges far_node_00001100101110_ranges)

private theorem far_node_00001100101110_valid : far_node_00001100101110.Valid rect_00001100101110 := farRanges_valid rect_00001100101110 far_node_00001100101110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100101111 : RayRectangle := (rect_0000110010111.half true true)

private def far_node_00001100101111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_196,power_1),(power_174,power_178),(power_179,power_175),(power_40,power_205),(power_206,power_43)]

private def far_node_00001100101111 : UniformFarTree := .leaf (farRanges far_node_00001100101111_ranges)

private theorem far_node_00001100101111_valid : far_node_00001100101111.Valid rect_00001100101111 := farRanges_valid rect_00001100101111 far_node_00001100101111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110010111 : UniformFarTree := .split true far_node_00001100101110 far_node_00001100101111

private theorem far_node_0000110010111_valid : far_node_0000110010111.Valid rect_0000110010111 := ⟨far_node_00001100101110_valid, far_node_00001100101111_valid⟩

private def far_node_000011001011 : UniformFarTree := .split false far_node_0000110010110 far_node_0000110010111

private theorem far_node_000011001011_valid : far_node_000011001011.Valid rect_000011001011 := ⟨far_node_0000110010110_valid, far_node_0000110010111_valid⟩

private def far_node_00001100101 : UniformFarTree := .split true far_node_000011001010 far_node_000011001011

private theorem far_node_00001100101_valid : far_node_00001100101.Valid rect_00001100101 := ⟨far_node_000011001010_valid, far_node_000011001011_valid⟩

private def far_node_0000110010 : UniformFarTree := .split false far_node_00001100100 far_node_00001100101

private theorem far_node_0000110010_valid : far_node_0000110010.Valid rect_0000110010 := ⟨far_node_00001100100_valid, far_node_00001100101_valid⟩

private def rect_0000110011 : RayRectangle := (rect_000011001.half true true)

private def rect_00001100110 : RayRectangle := (rect_0000110011.half false false)

private def rect_000011001100 : RayRectangle := (rect_00001100110.half true false)

private def rect_0000110011000 : RayRectangle := (rect_000011001100.half false false)

private def rect_00001100110000 : RayRectangle := (rect_0000110011000.half true false)

private def far_node_00001100110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_29),(power_1,power_29),(power_76,power_174),(power_175,power_77),(power_195,power_194),(power_195,power_194)]

private def far_node_00001100110000 : UniformFarTree := .leaf (farRanges far_node_00001100110000_ranges)

private theorem far_node_00001100110000_valid : far_node_00001100110000.Valid rect_00001100110000 := farRanges_valid rect_00001100110000 far_node_00001100110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100110001 : RayRectangle := (rect_0000110011000.half true true)

private def far_node_00001100110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_1,power_29),(power_29,power_21),(power_172,power_176),(power_177,power_173),(power_193,power_204),(power_203,power_193)]

private def far_node_00001100110001 : UniformFarTree := .leaf (farRanges far_node_00001100110001_ranges)

private theorem far_node_00001100110001_valid : far_node_00001100110001.Valid rect_00001100110001 := farRanges_valid rect_00001100110001 far_node_00001100110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110011000 : UniformFarTree := .split true far_node_00001100110000 far_node_00001100110001

private theorem far_node_0000110011000_valid : far_node_0000110011000.Valid rect_0000110011000 := ⟨far_node_00001100110000_valid, far_node_00001100110001_valid⟩

private def rect_0000110011001 : RayRectangle := (rect_000011001100.half false true)

private def rect_00001100110010 : RayRectangle := (rect_0000110011001.half true false)

private def far_node_00001100110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_21),(power_1,power_29),(power_172,power_176),(power_177,power_173),(power_203,power_193),(power_193,power_204)]

private def far_node_00001100110010 : UniformFarTree := .leaf (farRanges far_node_00001100110010_ranges)

private theorem far_node_00001100110010_valid : far_node_00001100110010.Valid rect_00001100110010 := farRanges_valid rect_00001100110010 far_node_00001100110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100110011 : RayRectangle := (rect_0000110011001.half true true)

private def far_node_00001100110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_21),(power_29,power_21),(power_174,power_178),(power_179,power_175),(power_195,power_194),(power_195,power_194)]

private def far_node_00001100110011 : UniformFarTree := .leaf (farRanges far_node_00001100110011_ranges)

private theorem far_node_00001100110011_valid : far_node_00001100110011.Valid rect_00001100110011 := farRanges_valid rect_00001100110011 far_node_00001100110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110011001 : UniformFarTree := .split true far_node_00001100110010 far_node_00001100110011

private theorem far_node_0000110011001_valid : far_node_0000110011001.Valid rect_0000110011001 := ⟨far_node_00001100110010_valid, far_node_00001100110011_valid⟩

private def far_node_000011001100 : UniformFarTree := .split false far_node_0000110011000 far_node_0000110011001

private theorem far_node_000011001100_valid : far_node_000011001100.Valid rect_000011001100 := ⟨far_node_0000110011000_valid, far_node_0000110011001_valid⟩

private def rect_000011001101 : RayRectangle := (rect_00001100110.half true true)

private def rect_0000110011010 : RayRectangle := (rect_000011001101.half false false)

private def far_node_0000110011010 : UniformFarTree := .excluded

private theorem far_node_0000110011010_valid : far_node_0000110011010.Valid rect_0000110011010 := by decide +kernel

private def rect_0000110011011 : RayRectangle := (rect_000011001101.half false true)

private def far_node_0000110011011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_29,power_21),(power_21,power_13),(power_176,power_182),(power_183,power_177),(power_193,power_206),(power_205,power_193)]

private def far_node_0000110011011 : UniformFarTree := .leaf (farRanges far_node_0000110011011_ranges)

private theorem far_node_0000110011011_valid : far_node_0000110011011.Valid rect_0000110011011 := farRanges_valid rect_0000110011011 far_node_0000110011011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011001101 : UniformFarTree := .split false far_node_0000110011010 far_node_0000110011011

private theorem far_node_000011001101_valid : far_node_000011001101.Valid rect_000011001101 := ⟨far_node_0000110011010_valid, far_node_0000110011011_valid⟩

private def far_node_00001100110 : UniformFarTree := .split true far_node_000011001100 far_node_000011001101

private theorem far_node_00001100110_valid : far_node_00001100110.Valid rect_00001100110 := ⟨far_node_000011001100_valid, far_node_000011001101_valid⟩

private def rect_00001100111 : RayRectangle := (rect_0000110011.half false true)

private def rect_000011001110 : RayRectangle := (rect_00001100111.half true false)

private def rect_0000110011100 : RayRectangle := (rect_000011001110.half false false)

private def rect_00001100111000 : RayRectangle := (rect_0000110011100.half true false)

private def far_node_00001100111000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_1,power_29),(power_174,power_178),(power_179,power_175),(power_205,power_195),(power_194,power_206)]

private def far_node_00001100111000 : UniformFarTree := .leaf (farRanges far_node_00001100111000_ranges)

private theorem far_node_00001100111000_valid : far_node_00001100111000.Valid rect_00001100111000 := farRanges_valid rect_00001100111000 far_node_00001100111000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001100111001 : RayRectangle := (rect_0000110011100.half true true)

private def far_node_00001100111001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_29,power_21),(power_176,power_180),(power_181,power_177),(power_203,power_193),(power_193,power_204)]

private def far_node_00001100111001 : UniformFarTree := .leaf (farRanges far_node_00001100111001_ranges)

private theorem far_node_00001100111001_valid : far_node_00001100111001.Valid rect_00001100111001 := farRanges_valid rect_00001100111001 far_node_00001100111001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000110011100 : UniformFarTree := .split true far_node_00001100111000 far_node_00001100111001

private theorem far_node_0000110011100_valid : far_node_0000110011100.Valid rect_0000110011100 := ⟨far_node_00001100111000_valid, far_node_00001100111001_valid⟩

private def rect_0000110011101 : RayRectangle := (rect_000011001110.half false true)

private def far_node_0000110011101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_1,power_21),(power_176,power_182),(power_183,power_177),(power_41,power_195),(power_194,power_42)]

private def far_node_0000110011101 : UniformFarTree := .leaf (farRanges far_node_0000110011101_ranges)

private theorem far_node_0000110011101_valid : far_node_0000110011101.Valid rect_0000110011101 := farRanges_valid rect_0000110011101 far_node_0000110011101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011001110 : UniformFarTree := .split false far_node_0000110011100 far_node_0000110011101

private theorem far_node_000011001110_valid : far_node_000011001110.Valid rect_000011001110 := ⟨far_node_0000110011100_valid, far_node_0000110011101_valid⟩

private def rect_000011001111 : RayRectangle := (rect_00001100111.half true true)

private def rect_0000110011110 : RayRectangle := (rect_000011001111.half false false)

private def far_node_0000110011110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_21,power_57),(power_21,power_13),(power_178,power_184),(power_185,power_179),(power_195,power_204),(power_203,power_194)]

private def far_node_0000110011110 : UniformFarTree := .leaf (farRanges far_node_0000110011110_ranges)

private theorem far_node_0000110011110_valid : far_node_0000110011110.Valid rect_0000110011110 := farRanges_valid rect_0000110011110 far_node_0000110011110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000110011111 : RayRectangle := (rect_000011001111.half false true)

private def far_node_0000110011111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_21,power_13),(power_180,power_186),(power_187,power_181),(power_203,power_194),(power_195,power_204)]

private def far_node_0000110011111 : UniformFarTree := .leaf (farRanges far_node_0000110011111_ranges)

private theorem far_node_0000110011111_valid : far_node_0000110011111.Valid rect_0000110011111 := farRanges_valid rect_0000110011111 far_node_0000110011111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011001111 : UniformFarTree := .split false far_node_0000110011110 far_node_0000110011111

private theorem far_node_000011001111_valid : far_node_000011001111.Valid rect_000011001111 := ⟨far_node_0000110011110_valid, far_node_0000110011111_valid⟩

private def far_node_00001100111 : UniformFarTree := .split true far_node_000011001110 far_node_000011001111

private theorem far_node_00001100111_valid : far_node_00001100111.Valid rect_00001100111 := ⟨far_node_000011001110_valid, far_node_000011001111_valid⟩

private def far_node_0000110011 : UniformFarTree := .split false far_node_00001100110 far_node_00001100111

private theorem far_node_0000110011_valid : far_node_0000110011.Valid rect_0000110011 := ⟨far_node_00001100110_valid, far_node_00001100111_valid⟩

private def far_node_000011001 : UniformFarTree := .split true far_node_0000110010 far_node_0000110011

private theorem far_node_000011001_valid : far_node_000011001.Valid rect_000011001 := ⟨far_node_0000110010_valid, far_node_0000110011_valid⟩

private def far_node_00001100 : UniformFarTree := .split false far_node_000011000 far_node_000011001

private theorem far_node_00001100_valid : far_node_00001100.Valid rect_00001100 := ⟨far_node_000011000_valid, far_node_000011001_valid⟩

private def rect_00001101 : RayRectangle := (rect_0000110.half true true)

private def rect_000011010 : RayRectangle := (rect_00001101.half false false)

private def far_node_000011010 : UniformFarTree := .excluded

private theorem far_node_000011010_valid : far_node_000011010.Valid rect_000011010 := by decide +kernel

private def rect_000011011 : RayRectangle := (rect_00001101.half false true)

private def rect_0000110110 : RayRectangle := (rect_000011011.half true false)

private def rect_00001101100 : RayRectangle := (rect_0000110110.half false false)

private def far_node_00001101100 : UniformFarTree := .excluded

private theorem far_node_00001101100_valid : far_node_00001101100.Valid rect_00001101100 := by decide +kernel

private def rect_00001101101 : RayRectangle := (rect_0000110110.half false true)

private def rect_000011011010 : RayRectangle := (rect_00001101101.half true false)

private def rect_0000110110100 : RayRectangle := (rect_000011011010.half false false)

private def far_node_0000110110100 : UniformFarTree := .excluded

private theorem far_node_0000110110100_valid : far_node_0000110110100.Valid rect_0000110110100 := by decide +kernel

private def rect_0000110110101 : RayRectangle := (rect_000011011010.half false true)

private def power_207 : FarPower := ⟨(89/64:ℚ), ⟨⟨(16864837982927/10000000000000:ℚ), (16864860227887/10000000000000:ℚ)⟩, ⟨89, 64, 0⟩, ⟨16864837982927, 10000000000000, 0⟩, ⟨16864860227887, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_208 : FarPower := ⟨(39/64:ℚ), ⟨⟨(4560893040451/10000000000000:ℚ), (912180415379/2000000000000:ℚ)⟩, ⟨39, 32, -1⟩, ⟨4560893040451, 2500000000000, -2⟩, ⟨912180415379, 500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0000110110101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_57,power_13),(power_13,power_135),(power_184,power_207),(power_208,power_185),(power_193,power_206),(power_205,power_193)]

private def far_node_0000110110101 : UniformFarTree := .leaf (farRanges far_node_0000110110101_ranges)

private theorem far_node_0000110110101_valid : far_node_0000110110101.Valid rect_0000110110101 := farRanges_valid rect_0000110110101 far_node_0000110110101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011011010 : UniformFarTree := .split false far_node_0000110110100 far_node_0000110110101

private theorem far_node_000011011010_valid : far_node_000011011010.Valid rect_000011011010 := ⟨far_node_0000110110100_valid, far_node_0000110110101_valid⟩

private def rect_000011011011 : RayRectangle := (rect_00001101101.half true true)

private def far_node_000011011011 : UniformFarTree := .excluded

private theorem far_node_000011011011_valid : far_node_000011011011.Valid rect_000011011011 := by decide +kernel

private def far_node_00001101101 : UniformFarTree := .split true far_node_000011011010 far_node_000011011011

private theorem far_node_00001101101_valid : far_node_00001101101.Valid rect_00001101101 := ⟨far_node_000011011010_valid, far_node_000011011011_valid⟩

private def far_node_0000110110 : UniformFarTree := .split false far_node_00001101100 far_node_00001101101

private theorem far_node_0000110110_valid : far_node_0000110110.Valid rect_0000110110 := ⟨far_node_00001101100_valid, far_node_00001101101_valid⟩

private def rect_0000110111 : RayRectangle := (rect_000011011.half true true)

private def far_node_0000110111 : UniformFarTree := .excluded

private theorem far_node_0000110111_valid : far_node_0000110111.Valid rect_0000110111 := by decide +kernel

private def far_node_000011011 : UniformFarTree := .split true far_node_0000110110 far_node_0000110111

private theorem far_node_000011011_valid : far_node_000011011.Valid rect_000011011 := ⟨far_node_0000110110_valid, far_node_0000110111_valid⟩

private def far_node_00001101 : UniformFarTree := .split false far_node_000011010 far_node_000011011

private theorem far_node_00001101_valid : far_node_00001101.Valid rect_00001101 := ⟨far_node_000011010_valid, far_node_000011011_valid⟩

private def far_node_0000110 : UniformFarTree := .split true far_node_00001100 far_node_00001101

private theorem far_node_0000110_valid : far_node_0000110.Valid rect_0000110 := ⟨far_node_00001100_valid, far_node_00001101_valid⟩

private def rect_0000111 : RayRectangle := (rect_000011.half false true)

private def rect_00001110 : RayRectangle := (rect_0000111.half true false)

private def rect_000011100 : RayRectangle := (rect_00001110.half false false)

private def rect_0000111000 : RayRectangle := (rect_000011100.half true false)

private def rect_00001110000 : RayRectangle := (rect_0000111000.half false false)

private def rect_000011100000 : RayRectangle := (rect_00001110000.half true false)

private def rect_0000111000000 : RayRectangle := (rect_000011100000.half false false)

private def rect_00001110000000 : RayRectangle := (rect_0000111000000.half true false)

private def far_node_00001110000000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_3,power_198),(power_76,power_174),(power_175,power_77),(power_64,power_48),(power_49,power_65)]

private def far_node_00001110000000 : UniformFarTree := .leaf (farRanges far_node_00001110000000_ranges)

private theorem far_node_00001110000000_valid : far_node_00001110000000.Valid rect_00001110000000 := farRanges_valid rect_00001110000000 far_node_00001110000000_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001110000001 : RayRectangle := (rect_0000111000000.half true true)

private def far_node_00001110000001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_198,power_189),(power_172,power_176),(power_177,power_173),(power_50,power_46),(power_47,power_51)]

private def far_node_00001110000001 : UniformFarTree := .leaf (farRanges far_node_00001110000001_ranges)

private theorem far_node_00001110000001_valid : far_node_00001110000001.Valid rect_00001110000001 := farRanges_valid rect_00001110000001 far_node_00001110000001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000111000000 : UniformFarTree := .split true far_node_00001110000000 far_node_00001110000001

private theorem far_node_0000111000000_valid : far_node_0000111000000.Valid rect_0000111000000 := ⟨far_node_00001110000000_valid, far_node_00001110000001_valid⟩

private def rect_0000111000001 : RayRectangle := (rect_000011100000.half false true)

private def rect_00001110000010 : RayRectangle := (rect_0000111000001.half true false)

private def far_node_00001110000010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_3,power_198),(power_172,power_176),(power_177,power_173),(power_66,power_50),(power_51,power_67)]

private def far_node_00001110000010 : UniformFarTree := .leaf (farRanges far_node_00001110000010_ranges)

private theorem far_node_00001110000010_valid : far_node_00001110000010.Valid rect_00001110000010 := farRanges_valid rect_00001110000010 far_node_00001110000010_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001110000011 : RayRectangle := (rect_0000111000001.half true true)

private def far_node_00001110000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_198,power_189),(power_174,power_178),(power_179,power_175),(power_64,power_48),(power_49,power_65)]

private def far_node_00001110000011 : UniformFarTree := .leaf (farRanges far_node_00001110000011_ranges)

private theorem far_node_00001110000011_valid : far_node_00001110000011.Valid rect_00001110000011 := farRanges_valid rect_00001110000011 far_node_00001110000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000111000001 : UniformFarTree := .split true far_node_00001110000010 far_node_00001110000011

private theorem far_node_0000111000001_valid : far_node_0000111000001.Valid rect_0000111000001 := ⟨far_node_00001110000010_valid, far_node_00001110000011_valid⟩

private def far_node_000011100000 : UniformFarTree := .split false far_node_0000111000000 far_node_0000111000001

private theorem far_node_000011100000_valid : far_node_000011100000.Valid rect_000011100000 := ⟨far_node_0000111000000_valid, far_node_0000111000001_valid⟩

private def rect_000011100001 : RayRectangle := (rect_00001110000.half true true)

private def rect_0000111000010 : RayRectangle := (rect_000011100001.half false false)

private def rect_00001110000100 : RayRectangle := (rect_0000111000010.half true false)

private def far_node_00001110000100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_189,power_196),(power_174,power_178),(power_179,power_175),(power_48,power_40),(power_43,power_49)]

private def far_node_00001110000100 : UniformFarTree := .leaf (farRanges far_node_00001110000100_ranges)

private theorem far_node_00001110000100_valid : far_node_00001110000100.Valid rect_00001110000100 := farRanges_valid rect_00001110000100 far_node_00001110000100_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001110000101 : RayRectangle := (rect_0000111000010.half true true)

private def far_node_00001110000101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_196,power_1),(power_176,power_180),(power_181,power_177),(power_46,power_41),(power_42,power_47)]

private def far_node_00001110000101 : UniformFarTree := .leaf (farRanges far_node_00001110000101_ranges)

private theorem far_node_00001110000101_valid : far_node_00001110000101.Valid rect_00001110000101 := farRanges_valid rect_00001110000101 far_node_00001110000101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000111000010 : UniformFarTree := .split true far_node_00001110000100 far_node_00001110000101

private theorem far_node_0000111000010_valid : far_node_0000111000010.Valid rect_0000111000010 := ⟨far_node_00001110000100_valid, far_node_00001110000101_valid⟩

private def rect_0000111000011 : RayRectangle := (rect_000011100001.half false true)

private def far_node_0000111000011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_189,power_1),(power_176,power_182),(power_183,power_177),(power_50,power_40),(power_43,power_51)]

private def far_node_0000111000011 : UniformFarTree := .leaf (farRanges far_node_0000111000011_ranges)

private theorem far_node_0000111000011_valid : far_node_0000111000011.Valid rect_0000111000011 := farRanges_valid rect_0000111000011 far_node_0000111000011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011100001 : UniformFarTree := .split false far_node_0000111000010 far_node_0000111000011

private theorem far_node_000011100001_valid : far_node_000011100001.Valid rect_000011100001 := ⟨far_node_0000111000010_valid, far_node_0000111000011_valid⟩

private def far_node_00001110000 : UniformFarTree := .split true far_node_000011100000 far_node_000011100001

private theorem far_node_00001110000_valid : far_node_00001110000.Valid rect_00001110000 := ⟨far_node_000011100000_valid, far_node_000011100001_valid⟩

private def rect_00001110001 : RayRectangle := (rect_0000111000.half false true)

private def rect_000011100010 : RayRectangle := (rect_00001110001.half true false)

private def rect_0000111000100 : RayRectangle := (rect_000011100010.half false false)

private def far_node_0000111000100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_3,power_189),(power_174,power_180),(power_181,power_175),(power_68,power_50),(power_51,power_69)]

private def far_node_0000111000100 : UniformFarTree := .leaf (farRanges far_node_0000111000100_ranges)

private theorem far_node_0000111000100_valid : far_node_0000111000100.Valid rect_0000111000100 := farRanges_valid rect_0000111000100 far_node_0000111000100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111000101 : RayRectangle := (rect_000011100010.half false true)

private def far_node_0000111000101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_3,power_189),(power_176,power_182),(power_183,power_177),(power_70,power_64),(power_65,power_71)]

private def far_node_0000111000101 : UniformFarTree := .leaf (farRanges far_node_0000111000101_ranges)

private theorem far_node_0000111000101_valid : far_node_0000111000101.Valid rect_0000111000101 := farRanges_valid rect_0000111000101 far_node_0000111000101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011100010 : UniformFarTree := .split false far_node_0000111000100 far_node_0000111000101

private theorem far_node_000011100010_valid : far_node_000011100010.Valid rect_000011100010 := ⟨far_node_0000111000100_valid, far_node_0000111000101_valid⟩

private def rect_000011100011 : RayRectangle := (rect_00001110001.half true true)

private def rect_0000111000110 : RayRectangle := (rect_000011100011.half false false)

private def far_node_0000111000110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_189,power_1),(power_178,power_184),(power_185,power_179),(power_64,power_46),(power_47,power_65)]

private def far_node_0000111000110 : UniformFarTree := .leaf (farRanges far_node_0000111000110_ranges)

private theorem far_node_0000111000110_valid : far_node_0000111000110.Valid rect_0000111000110 := farRanges_valid rect_0000111000110 far_node_0000111000110_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111000111 : RayRectangle := (rect_000011100011.half false true)

private def far_node_0000111000111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_189,power_1),(power_180,power_186),(power_187,power_181),(power_66,power_48),(power_49,power_67)]

private def far_node_0000111000111 : UniformFarTree := .leaf (farRanges far_node_0000111000111_ranges)

private theorem far_node_0000111000111_valid : far_node_0000111000111.Valid rect_0000111000111 := farRanges_valid rect_0000111000111 far_node_0000111000111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011100011 : UniformFarTree := .split false far_node_0000111000110 far_node_0000111000111

private theorem far_node_000011100011_valid : far_node_000011100011.Valid rect_000011100011 := ⟨far_node_0000111000110_valid, far_node_0000111000111_valid⟩

private def far_node_00001110001 : UniformFarTree := .split true far_node_000011100010 far_node_000011100011

private theorem far_node_00001110001_valid : far_node_00001110001.Valid rect_00001110001 := ⟨far_node_000011100010_valid, far_node_000011100011_valid⟩

private def far_node_0000111000 : UniformFarTree := .split false far_node_00001110000 far_node_00001110001

private theorem far_node_0000111000_valid : far_node_0000111000.Valid rect_0000111000 := ⟨far_node_00001110000_valid, far_node_00001110001_valid⟩

private def rect_0000111001 : RayRectangle := (rect_000011100.half true true)

private def rect_00001110010 : RayRectangle := (rect_0000111001.half false false)

private def rect_000011100100 : RayRectangle := (rect_00001110010.half true false)

private def rect_0000111001000 : RayRectangle := (rect_000011100100.half false false)

private def far_node_0000111001000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_1,power_21),(power_178,power_184),(power_185,power_179),(power_40,power_203),(power_204,power_43)]

private def far_node_0000111001000 : UniformFarTree := .leaf (farRanges far_node_0000111001000_ranges)

private theorem far_node_0000111001000_valid : far_node_0000111001000.Valid rect_0000111001000 := farRanges_valid rect_0000111001000 far_node_0000111001000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111001001 : RayRectangle := (rect_000011100100.half false true)

private def far_node_0000111001001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_1,power_21),(power_180,power_186),(power_187,power_181),(power_46,power_205),(power_206,power_47)]

private def far_node_0000111001001 : UniformFarTree := .leaf (farRanges far_node_0000111001001_ranges)

private theorem far_node_0000111001001_valid : far_node_0000111001001.Valid rect_0000111001001 := farRanges_valid rect_0000111001001 far_node_0000111001001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011100100 : UniformFarTree := .split false far_node_0000111001000 far_node_0000111001001

private theorem far_node_000011100100_valid : far_node_000011100100.Valid rect_000011100100 := ⟨far_node_0000111001000_valid, far_node_0000111001001_valid⟩

private def rect_000011100101 : RayRectangle := (rect_00001110010.half true true)

private def rect_0000111001010 : RayRectangle := (rect_000011100101.half false false)

private def power_209 : FarPower := ⟨(177/128:ℚ), ⟨⟨(16714915859577/10000000000000:ℚ), (16714937530113/10000000000000:ℚ)⟩, ⟨177, 128, 0⟩, ⟨16714915859577, 10000000000000, 0⟩, ⟨16714937530113, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_210 : FarPower := ⟨(79/128:ℚ), ⟨⟨(2326958763431/5000000000000:ℚ), (4653926510469/10000000000000:ℚ)⟩, ⟨79, 64, -1⟩, ⟨2326958763431, 1250000000000, -2⟩, ⟨4653926510469, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_0000111001010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_143),(power_21,power_13),(power_182,power_209),(power_210,power_183),(power_205,power_193),(power_193,power_206)]

private def far_node_0000111001010 : UniformFarTree := .leaf (farRanges far_node_0000111001010_ranges)

private theorem far_node_0000111001010_valid : far_node_0000111001010.Valid rect_0000111001010 := farRanges_valid rect_0000111001010 far_node_0000111001010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111001011 : RayRectangle := (rect_000011100101.half false true)

private def far_node_0000111001011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_143,power_135),(power_21,power_13),(power_184,power_207),(power_208,power_185),(power_41,power_195),(power_194,power_42)]

private def far_node_0000111001011 : UniformFarTree := .leaf (farRanges far_node_0000111001011_ranges)

private theorem far_node_0000111001011_valid : far_node_0000111001011.Valid rect_0000111001011 := farRanges_valid rect_0000111001011 far_node_0000111001011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011100101 : UniformFarTree := .split false far_node_0000111001010 far_node_0000111001011

private theorem far_node_000011100101_valid : far_node_000011100101.Valid rect_000011100101 := ⟨far_node_0000111001010_valid, far_node_0000111001011_valid⟩

private def far_node_00001110010 : UniformFarTree := .split true far_node_000011100100 far_node_000011100101

private theorem far_node_00001110010_valid : far_node_00001110010.Valid rect_00001110010 := ⟨far_node_000011100100_valid, far_node_000011100101_valid⟩

private def rect_00001110011 : RayRectangle := (rect_0000111001.half false true)

private def rect_000011100110 : RayRectangle := (rect_00001110011.half true false)

private def rect_0000111001100 : RayRectangle := (rect_000011100110.half false false)

private def far_node_0000111001100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_159),(power_1,power_21),(power_182,power_209),(power_210,power_183),(power_48,power_41),(power_42,power_49)]

private def far_node_0000111001100 : UniformFarTree := .leaf (farRanges far_node_0000111001100_ranges)

private theorem far_node_0000111001100_valid : far_node_0000111001100.Valid rect_0000111001100 := farRanges_valid rect_0000111001100 far_node_0000111001100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111001101 : RayRectangle := (rect_000011100110.half false true)

private def far_node_0000111001101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_159,power_79),(power_1,power_21),(power_184,power_207),(power_208,power_185),(power_50,power_40),(power_43,power_51)]

private def far_node_0000111001101 : UniformFarTree := .leaf (farRanges far_node_0000111001101_ranges)

private theorem far_node_0000111001101_valid : far_node_0000111001101.Valid rect_0000111001101 := farRanges_valid rect_0000111001101 far_node_0000111001101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011100110 : UniformFarTree := .split false far_node_0000111001100 far_node_0000111001101

private theorem far_node_000011100110_valid : far_node_000011100110.Valid rect_000011100110 := ⟨far_node_0000111001100_valid, far_node_0000111001101_valid⟩

private def rect_000011100111 : RayRectangle := (rect_00001110011.half true true)

private def power_211 : FarPower := ⟨(45/32:ℚ), ⟨⟨(2145770198003/1250000000000:ℚ), (8583092496823/5000000000000:ℚ)⟩, ⟨45, 32, 0⟩, ⟨2145770198003, 1250000000000, 0⟩, ⟨8583092496823, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_212 : FarPower := ⟨(19/32:ℚ), ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_000011100111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_79),(power_21,power_13),(power_186,power_211),(power_212,power_187),(power_46,power_203),(power_204,power_47)]

private def far_node_000011100111 : UniformFarTree := .leaf (farRanges far_node_000011100111_ranges)

private theorem far_node_000011100111_valid : far_node_000011100111.Valid rect_000011100111 := farRanges_valid rect_000011100111 far_node_000011100111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001110011 : UniformFarTree := .split true far_node_000011100110 far_node_000011100111

private theorem far_node_00001110011_valid : far_node_00001110011.Valid rect_00001110011 := ⟨far_node_000011100110_valid, far_node_000011100111_valid⟩

private def far_node_0000111001 : UniformFarTree := .split false far_node_00001110010 far_node_00001110011

private theorem far_node_0000111001_valid : far_node_0000111001.Valid rect_0000111001 := ⟨far_node_00001110010_valid, far_node_00001110011_valid⟩

private def far_node_000011100 : UniformFarTree := .split true far_node_0000111000 far_node_0000111001

private theorem far_node_000011100_valid : far_node_000011100.Valid rect_000011100 := ⟨far_node_0000111000_valid, far_node_0000111001_valid⟩

private def rect_000011101 : RayRectangle := (rect_00001110.half false true)

private def rect_0000111010 : RayRectangle := (rect_000011101.half true false)

private def rect_00001110100 : RayRectangle := (rect_0000111010.half false false)

private def rect_000011101000 : RayRectangle := (rect_00001110100.half true false)

private def rect_0000111010000 : RayRectangle := (rect_000011101000.half false false)

private def far_node_0000111010000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_3,power_189),(power_178,power_184),(power_185,power_179),(power_150,power_66),(power_67,power_151)]

private def far_node_0000111010000 : UniformFarTree := .leaf (farRanges far_node_0000111010000_ranges)

private theorem far_node_0000111010000_valid : far_node_0000111010000.Valid rect_0000111010000 := farRanges_valid rect_0000111010000 far_node_0000111010000_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111010001 : RayRectangle := (rect_000011101000.half false true)

private def far_node_0000111010001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_3,power_189),(power_180,power_186),(power_187,power_181),(power_152,power_68),(power_69,power_153)]

private def far_node_0000111010001 : UniformFarTree := .leaf (farRanges far_node_0000111010001_ranges)

private theorem far_node_0000111010001_valid : far_node_0000111010001.Valid rect_0000111010001 := farRanges_valid rect_0000111010001 far_node_0000111010001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011101000 : UniformFarTree := .split false far_node_0000111010000 far_node_0000111010001

private theorem far_node_000011101000_valid : far_node_000011101000.Valid rect_000011101000 := ⟨far_node_0000111010000_valid, far_node_0000111010001_valid⟩

private def rect_000011101001 : RayRectangle := (rect_00001110100.half true true)

private def rect_0000111010010 : RayRectangle := (rect_000011101001.half false false)

private def far_node_0000111010010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_105),(power_189,power_1),(power_182,power_209),(power_210,power_183),(power_68,power_50),(power_51,power_69)]

private def far_node_0000111010010 : UniformFarTree := .leaf (farRanges far_node_0000111010010_ranges)

private theorem far_node_0000111010010_valid : far_node_0000111010010.Valid rect_0000111010010 := farRanges_valid rect_0000111010010 far_node_0000111010010_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111010011 : RayRectangle := (rect_000011101001.half false true)

private def far_node_0000111010011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_105,power_97),(power_189,power_1),(power_184,power_207),(power_208,power_185),(power_70,power_64),(power_65,power_71)]

private def far_node_0000111010011 : UniformFarTree := .leaf (farRanges far_node_0000111010011_ranges)

private theorem far_node_0000111010011_valid : far_node_0000111010011.Valid rect_0000111010011 := farRanges_valid rect_0000111010011 far_node_0000111010011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011101001 : UniformFarTree := .split false far_node_0000111010010 far_node_0000111010011

private theorem far_node_000011101001_valid : far_node_000011101001.Valid rect_000011101001 := ⟨far_node_0000111010010_valid, far_node_0000111010011_valid⟩

private def far_node_00001110100 : UniformFarTree := .split true far_node_000011101000 far_node_000011101001

private theorem far_node_00001110100_valid : far_node_00001110100.Valid rect_00001110100 := ⟨far_node_000011101000_valid, far_node_000011101001_valid⟩

private def rect_00001110101 : RayRectangle := (rect_0000111010.half false true)

private def rect_000011101010 : RayRectangle := (rect_00001110101.half true false)

private def rect_0000111010100 : RayRectangle := (rect_000011101010.half false false)

private def far_node_0000111010100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_121),(power_3,power_189),(power_182,power_209),(power_210,power_183),(power_154,power_70),(power_71,power_155)]

private def far_node_0000111010100 : UniformFarTree := .leaf (farRanges far_node_0000111010100_ranges)

private theorem far_node_0000111010100_valid : far_node_0000111010100.Valid rect_0000111010100 := farRanges_valid rect_0000111010100 far_node_0000111010100_ranges (by decide +kernel) (by decide +kernel)

private def rect_0000111010101 : RayRectangle := (rect_000011101010.half false true)

private def far_node_0000111010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_121,power_89),(power_3,power_189),(power_184,power_207),(power_208,power_185),(power_156,power_150),(power_151,power_157)]

private def far_node_0000111010101 : UniformFarTree := .leaf (farRanges far_node_0000111010101_ranges)

private theorem far_node_0000111010101_valid : far_node_0000111010101.Valid rect_0000111010101 := farRanges_valid rect_0000111010101 far_node_0000111010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_000011101010 : UniformFarTree := .split false far_node_0000111010100 far_node_0000111010101

private theorem far_node_000011101010_valid : far_node_000011101010.Valid rect_000011101010 := ⟨far_node_0000111010100_valid, far_node_0000111010101_valid⟩

private def rect_000011101011 : RayRectangle := (rect_00001110101.half true true)

private def far_node_000011101011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_189,power_1),(power_186,power_211),(power_212,power_187),(power_152,power_66),(power_67,power_153)]

private def far_node_000011101011 : UniformFarTree := .leaf (farRanges far_node_000011101011_ranges)

private theorem far_node_000011101011_valid : far_node_000011101011.Valid rect_000011101011 := farRanges_valid rect_000011101011 far_node_000011101011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001110101 : UniformFarTree := .split true far_node_000011101010 far_node_000011101011

private theorem far_node_00001110101_valid : far_node_00001110101.Valid rect_00001110101 := ⟨far_node_000011101010_valid, far_node_000011101011_valid⟩

private def far_node_0000111010 : UniformFarTree := .split false far_node_00001110100 far_node_00001110101

private theorem far_node_0000111010_valid : far_node_0000111010.Valid rect_0000111010 := ⟨far_node_00001110100_valid, far_node_00001110101_valid⟩

private def rect_0000111011 : RayRectangle := (rect_000011101.half true true)

private def rect_00001110110 : RayRectangle := (rect_0000111011.half false false)

private def rect_000011101100 : RayRectangle := (rect_00001110110.half true false)

private def far_node_000011101100_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_97),(power_1,power_21),(power_186,power_211),(power_212,power_187),(power_66,power_46),(power_47,power_67)]

private def far_node_000011101100 : UniformFarTree := .leaf (farRanges far_node_000011101100_ranges)

private theorem far_node_000011101100_valid : far_node_000011101100.Valid rect_000011101100 := farRanges_valid rect_000011101100 far_node_000011101100_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011101101 : RayRectangle := (rect_00001110110.half true true)

private def power_213 : FarPower := ⟨(91/64:ℚ), ⟨⟨(17469450061707/10000000000000:ℚ), (8734737328533/5000000000000:ℚ)⟩, ⟨91, 64, 0⟩, ⟨17469450061707, 10000000000000, 0⟩, ⟨8734737328533, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_214 : FarPower := ⟨(37/64:ℚ), ⟨⟨(4195783213477/10000000000000:ℚ), (4195792410063/10000000000000:ℚ)⟩, ⟨37, 32, -1⟩, ⟨4195783213477, 2500000000000, -2⟩, ⟨4195792410063, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_000011101101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_97),(power_21,power_13),(power_207,power_213),(power_214,power_208),(power_50,power_41),(power_42,power_51)]

private def far_node_000011101101 : UniformFarTree := .leaf (farRanges far_node_000011101101_ranges)

private theorem far_node_000011101101_valid : far_node_000011101101.Valid rect_000011101101 := farRanges_valid rect_000011101101 far_node_000011101101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001110110 : UniformFarTree := .split true far_node_000011101100 far_node_000011101101

private theorem far_node_00001110110_valid : far_node_00001110110.Valid rect_00001110110 := ⟨far_node_000011101100_valid, far_node_000011101101_valid⟩

private def rect_00001110111 : RayRectangle := (rect_0000111011.half false true)

private def rect_000011101110 : RayRectangle := (rect_00001110111.half true false)

private def far_node_000011101110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_1,power_21),(power_207,power_213),(power_214,power_208),(power_70,power_50),(power_51,power_71)]

private def far_node_000011101110 : UniformFarTree := .leaf (farRanges far_node_000011101110_ranges)

private theorem far_node_000011101110_valid : far_node_000011101110.Valid rect_000011101110 := farRanges_valid rect_000011101110 far_node_000011101110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011101111 : RayRectangle := (rect_00001110111.half true true)

private def power_215 : FarPower := ⟨(23/16:ℚ), ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩, by decide +kernel⟩

private def power_216 : FarPower := ⟨(9/16:ℚ), ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_000011101111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_21,power_13),(power_211,power_215),(power_216,power_212),(power_66,power_46),(power_47,power_67)]

private def far_node_000011101111 : UniformFarTree := .leaf (farRanges far_node_000011101111_ranges)

private theorem far_node_000011101111_valid : far_node_000011101111.Valid rect_000011101111 := farRanges_valid rect_000011101111 far_node_000011101111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001110111 : UniformFarTree := .split true far_node_000011101110 far_node_000011101111

private theorem far_node_00001110111_valid : far_node_00001110111.Valid rect_00001110111 := ⟨far_node_000011101110_valid, far_node_000011101111_valid⟩

private def far_node_0000111011 : UniformFarTree := .split false far_node_00001110110 far_node_00001110111

private theorem far_node_0000111011_valid : far_node_0000111011.Valid rect_0000111011 := ⟨far_node_00001110110_valid, far_node_00001110111_valid⟩

private def far_node_000011101 : UniformFarTree := .split true far_node_0000111010 far_node_0000111011

private theorem far_node_000011101_valid : far_node_000011101.Valid rect_000011101 := ⟨far_node_0000111010_valid, far_node_0000111011_valid⟩

private def far_node_00001110 : UniformFarTree := .split false far_node_000011100 far_node_000011101

private theorem far_node_00001110_valid : far_node_00001110.Valid rect_00001110 := ⟨far_node_000011100_valid, far_node_000011101_valid⟩

private def rect_00001111 : RayRectangle := (rect_0000111.half true true)

private def rect_000011110 : RayRectangle := (rect_00001111.half false false)

private def rect_0000111100 : RayRectangle := (rect_000011110.half true false)

private def rect_00001111000 : RayRectangle := (rect_0000111100.half false false)

private def rect_000011110000 : RayRectangle := (rect_00001111000.half true false)

private def far_node_000011110000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_135),(power_13,power_135),(power_186,power_211),(power_212,power_187),(power_203,power_204),(power_203,power_204)]

private def far_node_000011110000 : UniformFarTree := .leaf (farRanges far_node_000011110000_ranges)

private theorem far_node_000011110000_valid : far_node_000011110000.Valid rect_000011110000 := farRanges_valid rect_000011110000 far_node_000011110000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011110001 : RayRectangle := (rect_00001111000.half true true)

private def far_node_000011110001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_13,power_135),(power_135,power_79),(power_207,power_213),(power_214,power_208),(power_193,power_42),(power_41,power_193)]

private def far_node_000011110001 : UniformFarTree := .leaf (farRanges far_node_000011110001_ranges)

private theorem far_node_000011110001_valid : far_node_000011110001.Valid rect_000011110001 := farRanges_valid rect_000011110001 far_node_000011110001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001111000 : UniformFarTree := .split true far_node_000011110000 far_node_000011110001

private theorem far_node_00001111000_valid : far_node_00001111000.Valid rect_00001111000 := ⟨far_node_000011110000_valid, far_node_000011110001_valid⟩

private def rect_00001111001 : RayRectangle := (rect_0000111100.half false true)

private def rect_000011110010 : RayRectangle := (rect_00001111001.half true false)

private def far_node_000011110010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_79),(power_13,power_135),(power_207,power_213),(power_214,power_208),(power_41,power_193),(power_193,power_42)]

private def far_node_000011110010 : UniformFarTree := .leaf (farRanges far_node_000011110010_ranges)

private theorem far_node_000011110010_valid : far_node_000011110010.Valid rect_000011110010 := farRanges_valid rect_000011110010 far_node_000011110010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011110011 : RayRectangle := (rect_00001111001.half true true)

private def far_node_000011110011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_79),(power_135,power_79),(power_211,power_215),(power_216,power_212),(power_203,power_204),(power_203,power_204)]

private def far_node_000011110011 : UniformFarTree := .leaf (farRanges far_node_000011110011_ranges)

private theorem far_node_000011110011_valid : far_node_000011110011.Valid rect_000011110011 := farRanges_valid rect_000011110011 far_node_000011110011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001111001 : UniformFarTree := .split true far_node_000011110010 far_node_000011110011

private theorem far_node_00001111001_valid : far_node_00001111001.Valid rect_00001111001 := ⟨far_node_000011110010_valid, far_node_000011110011_valid⟩

private def far_node_0000111100 : UniformFarTree := .split false far_node_00001111000 far_node_00001111001

private theorem far_node_0000111100_valid : far_node_0000111100.Valid rect_0000111100 := ⟨far_node_00001111000_valid, far_node_00001111001_valid⟩

private def rect_0000111101 : RayRectangle := (rect_000011110.half true true)

private def rect_00001111010 : RayRectangle := (rect_0000111101.half false false)

private def far_node_00001111010 : UniformFarTree := .excluded

private theorem far_node_00001111010_valid : far_node_00001111010.Valid rect_00001111010 := by decide +kernel

private def rect_00001111011 : RayRectangle := (rect_0000111101.half false true)

private def rect_000011110110 : RayRectangle := (rect_00001111011.half true false)

private def power_217 : FarPower := ⟨(93/64:ℚ), ⟨⟨(18081885822389/10000000000000:ℚ), (9040956426201/5000000000000:ℚ)⟩, ⟨93, 64, 0⟩, ⟨18081885822389, 10000000000000, 0⟩, ⟨9040956426201, 5000000000000, 0⟩⟩, by decide +kernel⟩

private def power_218 : FarPower := ⟨(35/64:ℚ), ⟨⟨(384204128729/1000000000000:ℚ), (384205056253/1000000000000:ℚ)⟩, ⟨35, 32, -1⟩, ⟨384204128729, 250000000000, -2⟩, ⟨384205056253, 250000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_000011110110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_135,power_79),(power_79,power_97),(power_213,power_217),(power_218,power_214),(power_193,power_42),(power_41,power_193)]

private def far_node_000011110110 : UniformFarTree := .leaf (farRanges far_node_000011110110_ranges)

private theorem far_node_000011110110_valid : far_node_000011110110.Valid rect_000011110110 := farRanges_valid rect_000011110110 far_node_000011110110_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011110111 : RayRectangle := (rect_00001111011.half true true)

private def far_node_000011110111 : UniformFarTree := .excluded

private theorem far_node_000011110111_valid : far_node_000011110111.Valid rect_000011110111 := by decide +kernel

private def far_node_00001111011 : UniformFarTree := .split true far_node_000011110110 far_node_000011110111

private theorem far_node_00001111011_valid : far_node_00001111011.Valid rect_00001111011 := ⟨far_node_000011110110_valid, far_node_000011110111_valid⟩

private def far_node_0000111101 : UniformFarTree := .split false far_node_00001111010 far_node_00001111011

private theorem far_node_0000111101_valid : far_node_0000111101.Valid rect_0000111101 := ⟨far_node_00001111010_valid, far_node_00001111011_valid⟩

private def far_node_000011110 : UniformFarTree := .split true far_node_0000111100 far_node_0000111101

private theorem far_node_000011110_valid : far_node_000011110.Valid rect_000011110 := ⟨far_node_0000111100_valid, far_node_0000111101_valid⟩

private def rect_000011111 : RayRectangle := (rect_00001111.half false true)

private def rect_0000111110 : RayRectangle := (rect_000011111.half true false)

private def rect_00001111100 : RayRectangle := (rect_0000111110.half false false)

private def rect_000011111000 : RayRectangle := (rect_00001111100.half true false)

private def far_node_000011111000_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_97),(power_13,power_135),(power_211,power_215),(power_216,power_212),(power_46,power_203),(power_204,power_47)]

private def far_node_000011111000 : UniformFarTree := .leaf (farRanges far_node_000011111000_ranges)

private theorem far_node_000011111000_valid : far_node_000011111000.Valid rect_000011111000 := farRanges_valid rect_000011111000 far_node_000011111000_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011111001 : RayRectangle := (rect_00001111100.half true true)

private def far_node_000011111001_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_97),(power_135,power_79),(power_213,power_217),(power_218,power_214),(power_41,power_193),(power_193,power_42)]

private def far_node_000011111001 : UniformFarTree := .leaf (farRanges far_node_000011111001_ranges)

private theorem far_node_000011111001_valid : far_node_000011111001.Valid rect_000011111001 := farRanges_valid rect_000011111001 far_node_000011111001_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001111100 : UniformFarTree := .split true far_node_000011111000 far_node_000011111001

private theorem far_node_00001111100_valid : far_node_00001111100.Valid rect_00001111100 := ⟨far_node_000011111000_valid, far_node_000011111001_valid⟩

private def rect_00001111101 : RayRectangle := (rect_0000111110.half false true)

private def rect_000011111010 : RayRectangle := (rect_00001111101.half true false)

private def far_node_000011111010_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_13,power_135),(power_213,power_217),(power_218,power_214),(power_50,power_41),(power_42,power_51)]

private def far_node_000011111010 : UniformFarTree := .leaf (farRanges far_node_000011111010_ranges)

private theorem far_node_000011111010_valid : far_node_000011111010.Valid rect_000011111010 := farRanges_valid rect_000011111010 far_node_000011111010_ranges (by decide +kernel) (by decide +kernel)

private def rect_000011111011 : RayRectangle := (rect_00001111101.half true true)

private def power_219 : FarPower := ⟨(47/32:ℚ), ⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩, by decide +kernel⟩

private def power_220 : FarPower := ⟨(17/32:ℚ), ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_000011111011_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_135,power_79),(power_215,power_219),(power_220,power_216),(power_46,power_203),(power_204,power_47)]

private def far_node_000011111011 : UniformFarTree := .leaf (farRanges far_node_000011111011_ranges)

private theorem far_node_000011111011_valid : far_node_000011111011.Valid rect_000011111011 := farRanges_valid rect_000011111011 far_node_000011111011_ranges (by decide +kernel) (by decide +kernel)

private def far_node_00001111101 : UniformFarTree := .split true far_node_000011111010 far_node_000011111011

private theorem far_node_00001111101_valid : far_node_00001111101.Valid rect_00001111101 := ⟨far_node_000011111010_valid, far_node_000011111011_valid⟩

private def far_node_0000111110 : UniformFarTree := .split false far_node_00001111100 far_node_00001111101

private theorem far_node_0000111110_valid : far_node_0000111110.Valid rect_0000111110 := ⟨far_node_00001111100_valid, far_node_00001111101_valid⟩

private def rect_0000111111 : RayRectangle := (rect_000011111.half true true)

private def rect_00001111110 : RayRectangle := (rect_0000111111.half false false)

private def power_221 : FarPower := ⟨(95/64:ℚ), ⟨⟨(3740414996379/2000000000000:ℚ), (1168881533171/625000000000:ℚ)⟩, ⟨95, 64, 0⟩, ⟨3740414996379, 2000000000000, 0⟩, ⟨1168881533171, 625000000000, 0⟩⟩, by decide +kernel⟩

private def power_222 : FarPower := ⟨(33/64:ℚ), ⟨⟨(874983172001/2500000000000:ℚ), (3499941961099/10000000000000:ℚ)⟩, ⟨33, 32, -1⟩, ⟨874983172001, 625000000000, -2⟩, ⟨3499941961099, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00001111110_ranges : Fin (2+4) → FarPower × FarPower := ![(power_79,power_97),(power_79,power_89),(power_215,power_221),(power_222,power_216),(power_203,power_42),(power_41,power_204)]

private def far_node_00001111110 : UniformFarTree := .leaf (farRanges far_node_00001111110_ranges)

private theorem far_node_00001111110_valid : far_node_00001111110.Valid rect_00001111110 := farRanges_valid rect_00001111110 far_node_00001111110_ranges (by decide +kernel) (by decide +kernel)

private def rect_00001111111 : RayRectangle := (rect_0000111111.half false true)

private def power_223 : FarPower := ⟨(3/2:ℚ), ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_224 : FarPower := ⟨(1/2:ℚ), ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00001111111_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_79,power_89),(power_217,power_223),(power_224,power_218),(power_41,power_204),(power_203,power_42)]

private def far_node_00001111111 : UniformFarTree := .leaf (farRanges far_node_00001111111_ranges)

private theorem far_node_00001111111_valid : far_node_00001111111.Valid rect_00001111111 := farRanges_valid rect_00001111111 far_node_00001111111_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0000111111 : UniformFarTree := .split false far_node_00001111110 far_node_00001111111

private theorem far_node_0000111111_valid : far_node_0000111111.Valid rect_0000111111 := ⟨far_node_00001111110_valid, far_node_00001111111_valid⟩

private def far_node_000011111 : UniformFarTree := .split true far_node_0000111110 far_node_0000111111

private theorem far_node_000011111_valid : far_node_000011111.Valid rect_000011111 := ⟨far_node_0000111110_valid, far_node_0000111111_valid⟩

private def far_node_00001111 : UniformFarTree := .split false far_node_000011110 far_node_000011111

private theorem far_node_00001111_valid : far_node_00001111.Valid rect_00001111 := ⟨far_node_000011110_valid, far_node_000011111_valid⟩

private def far_node_0000111 : UniformFarTree := .split true far_node_00001110 far_node_00001111

private theorem far_node_0000111_valid : far_node_0000111.Valid rect_0000111 := ⟨far_node_00001110_valid, far_node_00001111_valid⟩

private def far_node_000011 : UniformFarTree := .split false far_node_0000110 far_node_0000111

private theorem far_node_000011_valid : far_node_000011.Valid rect_000011 := ⟨far_node_0000110_valid, far_node_0000111_valid⟩

private def far_node_00001 : UniformFarTree := .split true far_node_000010 far_node_000011

private theorem far_node_00001_valid : far_node_00001.Valid rect_00001 := ⟨far_node_000010_valid, far_node_000011_valid⟩

private def far_node_0000 : UniformFarTree := .split false far_node_00000 far_node_00001

private theorem far_node_0000_valid : far_node_0000.Valid rect_0000 := ⟨far_node_00000_valid, far_node_00001_valid⟩

private def rect_0001 : RayRectangle := (rect_000.half true true)

private def rect_00010 : RayRectangle := (rect_0001.half false false)

private def far_node_00010 : UniformFarTree := .excluded

private theorem far_node_00010_valid : far_node_00010.Valid rect_00010 := by decide +kernel

private def rect_00011 : RayRectangle := (rect_0001.half false true)

private def rect_000110 : RayRectangle := (rect_00011.half true false)

private def rect_0001100 : RayRectangle := (rect_000110.half false false)

private def far_node_0001100 : UniformFarTree := .excluded

private theorem far_node_0001100_valid : far_node_0001100.Valid rect_0001100 := by decide +kernel

private def rect_0001101 : RayRectangle := (rect_000110.half false true)

private def rect_00011010 : RayRectangle := (rect_0001101.half true false)

private def rect_000110100 : RayRectangle := (rect_00011010.half false false)

private def far_node_000110100 : UniformFarTree := .excluded

private theorem far_node_000110100_valid : far_node_000110100.Valid rect_000110100 := by decide +kernel

private def rect_000110101 : RayRectangle := (rect_00011010.half false true)

private def rect_0001101010 : RayRectangle := (rect_000110101.half true false)

private def rect_00011010100 : RayRectangle := (rect_0001101010.half false false)

private def far_node_00011010100 : UniformFarTree := .excluded

private theorem far_node_00011010100_valid : far_node_00011010100.Valid rect_00011010100 := by decide +kernel

private def rect_00011010101 : RayRectangle := (rect_0001101010.half false true)

private def power_225 : FarPower := ⟨(9/32:ℚ), ⟨⟨(83697312251/625000000000:ℚ), (66958189549/500000000000:ℚ)⟩, ⟨9, 8, -2⟩, ⟨83697312251, 78125000000, -3⟩, ⟨66958189549, 62500000000, -3⟩⟩, by decide +kernel⟩

private def power_226 : FarPower := ⟨(49/32:ℚ), ⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩, by decide +kernel⟩

private def power_227 : FarPower := ⟨(15/32:ℚ), ⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩, by decide +kernel⟩

private def far_node_00011010101_ranges : Fin (2+4) → FarPower × FarPower := ![(power_97,power_89),(power_89,power_225),(power_221,power_226),(power_227,power_222),(power_193,power_47),(power_46,power_193)]

private def far_node_00011010101 : UniformFarTree := .leaf (farRanges far_node_00011010101_ranges)

private theorem far_node_00011010101_valid : far_node_00011010101.Valid rect_00011010101 := farRanges_valid rect_00011010101 far_node_00011010101_ranges (by decide +kernel) (by decide +kernel)

private def far_node_0001101010 : UniformFarTree := .split false far_node_00011010100 far_node_00011010101

private theorem far_node_0001101010_valid : far_node_0001101010.Valid rect_0001101010 := ⟨far_node_00011010100_valid, far_node_00011010101_valid⟩

private def rect_0001101011 : RayRectangle := (rect_000110101.half true true)

private def far_node_0001101011 : UniformFarTree := .excluded

private theorem far_node_0001101011_valid : far_node_0001101011.Valid rect_0001101011 := by decide +kernel

private def far_node_000110101 : UniformFarTree := .split true far_node_0001101010 far_node_0001101011

private theorem far_node_000110101_valid : far_node_000110101.Valid rect_000110101 := ⟨far_node_0001101010_valid, far_node_0001101011_valid⟩

private def far_node_00011010 : UniformFarTree := .split false far_node_000110100 far_node_000110101

private theorem far_node_00011010_valid : far_node_00011010.Valid rect_00011010 := ⟨far_node_000110100_valid, far_node_000110101_valid⟩

private def rect_00011011 : RayRectangle := (rect_0001101.half true true)

private def far_node_00011011 : UniformFarTree := .excluded

private theorem far_node_00011011_valid : far_node_00011011.Valid rect_00011011 := by decide +kernel

private def far_node_0001101 : UniformFarTree := .split true far_node_00011010 far_node_00011011

private theorem far_node_0001101_valid : far_node_0001101.Valid rect_0001101 := ⟨far_node_00011010_valid, far_node_00011011_valid⟩

private def far_node_000110 : UniformFarTree := .split false far_node_0001100 far_node_0001101

private theorem far_node_000110_valid : far_node_000110.Valid rect_000110 := ⟨far_node_0001100_valid, far_node_0001101_valid⟩

private def rect_000111 : RayRectangle := (rect_00011.half true true)

private def far_node_000111 : UniformFarTree := .excluded

private theorem far_node_000111_valid : far_node_000111.Valid rect_000111 := by decide +kernel

private def far_node_00011 : UniformFarTree := .split true far_node_000110 far_node_000111

private theorem far_node_00011_valid : far_node_00011.Valid rect_00011 := ⟨far_node_000110_valid, far_node_000111_valid⟩

private def far_node_0001 : UniformFarTree := .split false far_node_00010 far_node_00011

private theorem far_node_0001_valid : far_node_0001.Valid rect_0001 := ⟨far_node_00010_valid, far_node_00011_valid⟩

private def far_node_000 : UniformFarTree := .split true far_node_0000 far_node_0001

private theorem far_node_000_valid : far_node_000.Valid rect_000 := ⟨far_node_0000_valid, far_node_0001_valid⟩

theorem uniform_far_subtree_certificate {x y : ℝ}
    (hx₀ : ((0:ℚ):ℝ)≤x) (hx₁ : x≤((1/4:ℚ):ℝ))
    (hy₀ : ((0:ℚ):ℝ)≤y) (hy₁ : y≤((1/2:ℚ):ℝ))
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have ax : (rect_000).horizontal.lo=(0:ℚ) := by decide +kernel
  have bx : (rect_000).horizontal.hi=(1/4:ℚ) := by decide +kernel
  have ay : (rect_000).vertical.lo=(0:ℚ) := by decide +kernel
  have by' : (rect_000).vertical.hi=(1/2:ℚ) := by decide +kernel
  exact UniformFarTree.sound far_node_000_valid
    (by simpa only [RatInterval.Contains,ax,bx] using And.intro hx₀ hx₁)
    (by simpa only [RatInterval.Contains,ay,by'] using And.intro hy₀ hy₁) hOrder hTail
end

section
open HlawkaSchatten.Threshold

private theorem uniform_moments_explicit (q x y : ℝ) :
    farMoments q x y=![|1+x+y|^q/3,|1-x-y|^q/3,|-1+x-y|^q/3,|-1-x+y|^q/3] := by
  funext i
  fin_cases i <;> rfl
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, 0≤x → x≤1/4 → 0≤y → y≤x → 7/25≤x+y →
      let q := Real.log 3 / Real.log 2
      let A := |1+x+y|^q/3
      let B := |1-x-y|^q/3
      let C := |-1+x-y|^q/3
      let D := |-1-x+y|^q/3
      let s := (1+x^q+y^q)/3-(A+B+C+D)/4-(67/50)*(13/200)^2
      let v := ((A-B)^2+(A-C)^2+(A-D)^2+(B-C)^2+(B-D)^2+(C-D)^2)/4
      0≤s ∧ (13/200)^2*v≤s^2 := by
  intro x y hx₀ hx₁ hy₀ hOrd hTail
  have hy₁ : y≤(1/2:ℝ) := by linarith only [hOrd,hx₁]
  have htail : (uniformTailSplit:ℝ)≤x+y := by norm_num [uniformTailSplit]; exact hTail
  have H := uniform_far_subtree_certificate (x:=x) (y:=y)
    (by simpa only [Rat.cast_div,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat] using hx₀)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx₁)
    (by simpa only [Rat.cast_zero] using hy₀)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hy₁) hOrd htail
  simpa [farSlack,farVariance,uniform_moments_explicit,allPairs,criticalQ,uniformRadius,
    uniformAxisGain,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] using H

#print axioms solution
