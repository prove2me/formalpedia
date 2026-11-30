-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_regular_zero_ray_g7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T00:56:27.292483+00:00
-- url     : https://prove2.me/submissions/1fd4e6bc-827e-4344-930c-3b19bd6d4f4e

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

namespace HlawkaExplicitZeroBox101Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)],![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)]⟩,
  ⟨![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)],![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)]⟩,
  ⟨![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)],![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)],![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)]⟩,
  ⟨![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)]⟩,
  ⟨![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)]⟩,
  ⟨![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)],![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)]⟩,
  ⟨![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)],![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (18512935/33554432:ℚ) (3896228509695,3896228509722) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (48595929/33554432:ℚ) (17986274365233,17986274365307) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (958631/4194304:ℚ) (963885987860,963885987878) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (5332825/4194304:ℚ) (14632128678165,14632128678205) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3055783/4194304:ℚ) (6053525662987,6053525663010) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (13457077/33554432:ℚ) (2350110161304,2350110161330) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (36874571/33554432:ℚ) (11613072646940,11613072646954) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (30234293/33554432:ℚ) (8477744609686,8477744609698) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (774473/8388608:ℚ) (229121194411,229121194420) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (7614135/8388608:ℚ) (8576729108214,8576729108226) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4968777/8388608:ℚ) (4360291294729,4360291294757) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(5429469/16777216:ℚ), (2151077/4194304:ℚ), (-1485875/8388608:ℚ)]

private def mixed_0000 : ℚ := (242351/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw19 := cornerPower qLo qHi (3050647/33554432:ℚ) (223607684159,223607684168) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (38892393/33554432:ℚ) (12636287909884,12636287909907) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (28216471/33554432:ℚ) (7598642579348,7598642579365) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw19,pw20,pw21,pw19]⟩

private def pw22 := cornerPower qLo qHi (24443/16777216:ℚ) (319264203,319264206) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (12607355/16777216:ℚ) (6357884437830,6357884437852) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (12558469/16777216:ℚ) (6318854392390,6318854392412) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8364165/16777216:ℚ) (3317952073336,3317952073363) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_00010 : Fin 3 → ℚ := ![(5976821/8388608:ℚ), (3380349/4194304:ℚ), (2519149/4194304:ℚ)]

private def mixed_00010 : ℚ := (1471623/2097152:ℚ)

private def form_00010 : CornerBilinear := cornerBilinearOf 0 shift_00010 mixed_00010

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010) (cross:=mixed_00010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010) (ps:=profiles) box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw31 := cornerPower qLo qHi (1158875/33554432:ℚ) (48221335781,48221335786) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (36589861/33554432:ℚ) (11471278283305,11471278283319) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (30519003/33554432:ℚ) (8604625197085,8604625197097) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw26,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (1504361/33554432:ℚ) (72918883500,72918883505) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (22475881/33554432:ℚ) (5298634409961,5298634409987) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (27855767/33554432:ℚ) (7445260882123,7445260882140) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (15272855/33554432:ℚ) (2872187597384,2872187597411) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_000110 : Fin 3 → ℚ := ![(11590441/16777216:ℚ), (6161669/8388608:ℚ), (538987/1048576:ℚ)]

private def mixed_000110 : ℚ := (436297/1048576:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 0 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw14] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private theorem check_0001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_omitted (r:=box_0001110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw43,pw26,![pw44,pw45,pw45,pw13]⟩

private def pw46 := cornerPower qLo qHi (909807/33554432:ℚ) (32860924295,32860924300) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (26075631/33554432:ℚ) (6705369717753,6705369717774) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (32644625/33554432:ℚ) (9573668573343,9573668573348) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (7478801/33554432:ℚ) (926263503750,926263503768) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw44,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (2651427/33554432:ℚ) (179037102287,179037102295) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (19428643/33554432:ℚ) (4206071322853,4206071322880) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (30903005/33554432:ℚ) (8776854345163,8776854345174) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (14125789/33554432:ℚ) (2537877553889,2537877553915) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw50,pw51,pw52,pw53]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_0001111 : Fin 3 → ℚ := ![(10642549/16777216:ℚ), (613171/1048576:ℚ), (29723/131072:ℚ)]

private def mixed_0001111 : ℚ := (-237259/524288:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 0 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt7 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw54,pw55,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 false check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw57 := cornerPower qLo qHi (4408589/16777216:ℚ) (1202418408270,1202418408290) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (12368627/16777216:ℚ) (6168129678870,6168129678893) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (21185805/16777216:ℚ) (14474262471788,14474262471827) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw57,pw58,pw57,pw59]⟩

private def pw60 := cornerPower qLo qHi (44703/16777216:ℚ) (831187728,831187731) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (8433311/16777216:ℚ) (3361531468552,3361531468580) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8343905/16777216:ℚ) (3305222962816,3305222962844) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (16732513/16777216:ℚ) (9957801496031,9957801496034) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(3890613/8388608:ℚ), (6653911/8388608:ℚ), (-64747/1048576:ℚ)]

private def mixed_0010 : ℚ := (1452601/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 0 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw65,pw30,pw28] (by decide +kernel) (gx:=gap5Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw66 := cornerPower qLo qHi (143309/4194304:ℚ) (47405909435,47405909439) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (3002419/4194304:ℚ) (5886830153275,5886830153299) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (2240461/4194304:ℚ) (3701510825432,3701510825459) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3289037/4194304:ℚ) (6802084049597,6802084049617) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (2619657/16777216:ℚ) (526946629635,526946629649) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (6813961/16777216:ℚ) (2397574297161,2397574297187) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (14157559/16777216:ℚ) (7640790857331,7640790857348) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (9963255/16777216:ℚ) (4378178120927,4378178120954) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw44,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(8950015/16777216:ℚ), (1606417/4194304:ℚ), (1366355/8388608:ℚ)]

private def mixed_00110 : ℚ := (-636467/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 0 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt10 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw42,pw42,pw75] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def pw76 := cornerPower qLo qHi (4084253/16777216:ℚ) (1065259715946,1065259715965) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (12692963/16777216:ℚ) (6426446339575,6426446339597) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw44,pw44,![pw76,pw76,pw77,pw77]⟩

private def gap6Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_00111 : Fin 3 → ℚ := ![(4304355/8388608:ℚ), (158139/524288:ℚ), (77377/2097152:ℚ)]

private def mixed_00111 : ℚ := (-846657/1048576:ℚ)

private def form_00111 : CornerBilinear := cornerBilinearOf 0 shift_00111 mixed_00111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111) (cross:=mixed_00111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111) (ps:=profiles) box_00111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw78,pw54,pw55] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def pw79 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw79,pw79,pw79,pw80]⟩

private def pw81 := cornerPower qLo qHi (26103771/33554432:ℚ) (6716842480799,6716842480820) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (7450661/33554432:ℚ) (920745687855,920745687873) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (41005093/33554432:ℚ) (13741402825014,13741402825046) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw81,pw82,pw82,pw83]⟩

private def gap7Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap8Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw85 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_01 : Fin 3 → ℚ := ![(4304355/8388608:ℚ), (-1158049/16777216:ℚ), (-52117/4194304:ℚ)]

private def mixed_01 : ℚ := (-4546041/8388608:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 0 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw17,pw84,pw85] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def box_100000 : RayRectangle := box_10000.half true false

private def box_1000000 : RayRectangle := box_100000.half false false

private theorem check_1000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000000 :=
  adaptiveCornerCheck_omitted (r:=box_1000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1000001 : RayRectangle := box_100000.half false true

private def box_10000010 : RayRectangle := box_1000001.half true false

private def box_100000100 : RayRectangle := box_10000010.half false false

private theorem check_100000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000100 :=
  adaptiveCornerCheck_omitted (r:=box_100000100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(1339159542896,1339159542917),
    (5634096291049,5634096291111),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100000101 : RayRectangle := box_10000010.half false true

private def box_1000001010 : RayRectangle := box_100000101.half true false

private def pw86 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (212861/4194304:ℚ) (88749295010,88749295016) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (2834301/4194304:ℚ) (5373005641477,5373005641502) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (3981443/4194304:ℚ) (9207656220172,9207656220181) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1360003/4194304:ℚ) (1677888436547,1677888436571) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw86,pw44,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1061719/16777216:ℚ) (125918376282,125918376289) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (11023191/16777216:ℚ) (5139050996640,5139050996666) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (16239785/16777216:ℚ) (9497061087057,9497061087064) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (5229737/16777216:ℚ) (1576262375449,1576262375472) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw86,pw91,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (3126441/33554432:ℚ) (232476842589,232476842598) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (18855081/33554432:ℚ) (4010973813071,4010973813099) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31476567/33554432:ℚ) (9036441225551,9036441225560) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (13650775/33554432:ℚ) (2403949845642,2403949845668) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw91,![pw96,pw97,pw98,pw99]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_1000001010 : Fin 3 → ℚ := ![(10331633/16777216:ℚ), (1148613/2097152:ℚ), (-84291/262144:ℚ)]

private def mixed_1000001010 : ℚ := (-851/1024:ℚ)

private def form_1000001010 : CornerBilinear := cornerBilinearOf 0 shift_1000001010 mixed_1000001010

private theorem check_1000001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000001010) (cross:=mixed_1000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000001010) (ps:=profiles) box_1000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt10 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw101,pw102,pw103] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1000001011 : RayRectangle := box_100000101.half true true

private def pw104 := cornerPower qLo qHi (1283089/16777216:ℚ) (169999573022,169999573030) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (10720273/16777216:ℚ) (4917026213871,4917026213897) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16542703/16777216:ℚ) (9779360442293,9779360442297) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (5008367/16777216:ℚ) (1471827941132,1471827941154) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw86,pw38,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (3619161/33554432:ℚ) (293167764712,293167764722) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (18299225/33554432:ℚ) (3825182153580,3825182153608) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32032423/33554432:ℚ) (9290669184644,9290669184652) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (13158055/33554432:ℚ) (2267882280722,2267882280748) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw112.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1000001011 : Fin 3 → ℚ := ![(10331403/16777216:ℚ), (1144129/2097152:ℚ), (-5261/16384:ℚ)]

private def mixed_1000001011 : ℚ := (-12495/16384:ℚ)

private def form_1000001011 : CornerBilinear := cornerBilinearOf 0 shift_1000001011 mixed_1000001011

private theorem check_1000001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000001011) (cross:=mixed_1000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000001011) (ps:=profiles) box_1000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw101,pw55,pw103] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_100000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000101 :=
  adaptiveCornerCheck_split box_100000101 true check_1000001010 check_1000001011

private theorem check_10000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000010 :=
  adaptiveCornerCheck_split box_10000010 false check_100000100 check_100000101

private def box_10000011 : RayRectangle := box_1000001.half true true

private def box_100000110 : RayRectangle := box_10000011.half false false

private theorem check_100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000110 :=
  adaptiveCornerCheck_omitted (r:=box_100000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100000111 : RayRectangle := box_10000011.half false true

private def box_1000001110 : RayRectangle := box_100000111.half true false

private def box_10000011100 : RayRectangle := box_1000001110.half false false

private theorem check_10000011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000011100 :=
  adaptiveCornerCheck_omitted (r:=box_10000011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(1709780940572,1709780940595),
    (5634096291049,5634096291111),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10000011101 : RayRectangle := box_1000001110.half false true

private def pw113 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3076353/33554432:ℚ) (226601437749,226601437757) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (19853569/33554432:ℚ) (4352804208502,4352804208529) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (32575231/33554432:ℚ) (9541432848761,9541432848767) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (11603711/33554432:ℚ) (1858188668018,1858188668042) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw113,pw38,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (890641/8388608:ℚ) (285934649012,285934649022) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4822801/8388608:ℚ) (4159010148240,4159010148267) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8284399/8388608:ℚ) (9803821799732,9803821799736) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2779375/8388608:ℚ) (1736303840051,1736303840074) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw113,pw118,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (515991/4194304:ℚ) (361123663004,361123663015) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (2219927/4194304:ℚ) (3647885867947,3647885867975) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4071529/4194304:ℚ) (9540040622387,9540040622393) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1581161/4194304:ℚ) (2130477969232,2130477969257) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw118,![pw123,pw124,pw125,pw126]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw127.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10000011101 : Fin 3 → ℚ := ![(10194021/16777216:ℚ), (17215/32768:ℚ), (-164927/524288:ℚ)]

private def mixed_10000011101 : ℚ := (-5639/8192:ℚ)

private def form_10000011101 : CornerBilinear := cornerBilinearOf 0 shift_10000011101 mixed_10000011101

private theorem check_10000011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000011101) (cross:=mixed_10000011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000011101) (ps:=profiles) box_10000011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw30,pw55,pw64] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1000001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000001110 :=
  adaptiveCornerCheck_split box_1000001110 false check_10000011100 check_10000011101

private def box_1000001111 : RayRectangle := box_100000111.half true true

private theorem check_1000001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000001111 :=
  adaptiveCornerCheck_omitted (r:=box_1000001111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(299723761657,299723761667),
    (2504042796019,2504042796085),
    (2962962962958,2962962963027)⟩,⟨(1709780940572,1709780940595),
    (5904169184603,5904169184663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000111 :=
  adaptiveCornerCheck_split box_100000111 true check_1000001110 check_1000001111

private theorem check_10000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000011 :=
  adaptiveCornerCheck_split box_10000011 false check_100000110 check_100000111

private theorem check_1000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000001 :=
  adaptiveCornerCheck_split box_1000001 true check_10000010 check_10000011

private theorem check_100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100000 :=
  adaptiveCornerCheck_split box_100000 false check_1000000 check_1000001

private def box_100001 : RayRectangle := box_10000.half true true

private def box_1000010 : RayRectangle := box_100001.half false false

private theorem check_1000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000010 :=
  adaptiveCornerCheck_omitted (r:=box_1000010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1000011 : RayRectangle := box_100001.half false true

private theorem check_1000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000011 :=
  adaptiveCornerCheck_omitted (r:=box_1000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100001 :=
  adaptiveCornerCheck_split box_100001 false check_1000010 check_1000011

private theorem check_10000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def box_100010 : RayRectangle := box_10001.half false false

private theorem check_100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100010 :=
  adaptiveCornerCheck_omitted (r:=box_100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (10000000000000,10000000000000),
    (8451144436577,8451144436606)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_100011 : RayRectangle := box_10001.half false true

private theorem check_100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100011 :=
  adaptiveCornerCheck_omitted (r:=box_100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_split box_10001 false check_100010 check_100011

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw128 := cornerPower qLo qHi (5920523/16777216:ℚ) (1918786451120,1918786451144) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (14309131/16777216:ℚ) (7770850842006,7770850842022) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (19245301/16777216:ℚ) (12430007533904,12430007533925) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw128,pw129,pw130,pw128]⟩

private def pw131 := cornerPower qLo qHi (11273445/16777216:ℚ) (5325191505039,5325191505065) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (22280987/16777216:ℚ) (15677990916693,15677990916743) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw131,pw131,pw132,pw131]⟩

private def pw133 := cornerPower qLo qHi (14258101/33554432:ℚ) (2575657627720,2575657627746) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (22646709/33554432:ℚ) (5362606219607,5362606219633) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (36073547/33554432:ℚ) (11215782165176,11215782165187) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (5869493/33554432:ℚ) (630879982894,630879982908) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (25670293/33554432:ℚ) (6540917063528,6540917063550) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (17281685/33554432:ℚ) (3493583857282,3493583857310) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (41438571/33554432:ℚ) (13972352896455,13972352896490) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw137,pw138,pw139,pw138]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(4399593/8388608:ℚ), (2483597/4194304:ℚ), (-1285657/2097152:ℚ)]

private def mixed_10010 : ℚ := (-176587/524288:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 0 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw54,pw140,pw101] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_omitted (r:=box_10011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def box_1010000 : RayRectangle := box_101000.half true false

private def box_10100000 : RayRectangle := box_1010000.half true false

private def pw141 := cornerPower qLo qHi (6384975/33554432:ℚ) (720926147317,720926147333) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (12676431/33554432:ℚ) (2137728339838,2137728339863) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (29266609/33554432:ℚ) (8051724584261,8051724584276) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (18780849/33554432:ℚ) (3985974335695,3985974335723) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw141,pw142,pw143,pw144]⟩

private def gap16Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_10100000 : Fin 3 → ℚ := ![(8950015/16777216:ℚ), (1606417/4194304:ℚ), (-68753/262144:ℚ)]

private def mixed_10100000 : ℚ := (-177927/262144:ℚ)

private def form_10100000 : CornerBilinear := cornerBilinearOf 0 shift_10100000 mixed_10100000

private theorem check_10100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100000) (cross:=mixed_10100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100000) (ps:=profiles) box_10100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt22 pt14 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw30,pw102,pw146] (by decide +kernel) (gx:=gap1Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10100001 : RayRectangle := box_1010000.half true true

private def box_101000010 : RayRectangle := box_10100001.half false false

private def pw147 := cornerPower qLo qHi (4651375/33554432:ℚ) (436350069131,436350069143) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (17234287/33554432:ℚ) (3478409320565,3478409320592) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33097361/33554432:ℚ) (9784961737351,9784961737355) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (12125841/33554432:ℚ) (1992444857037,1992444857061) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (5043777/33554432:ℚ) (496118415970,496118415983) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (15529537/33554432:ℚ) (2949070831121,2949070831149) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (30607807/33554432:ℚ) (8644342746148,8644342746160) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (15927743/33554432:ℚ) (3069820812406,3069820812433) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw151,pw38,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (6156821/33554432:ℚ) (680525074652,680525074667) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (14545429/33554432:ℚ) (2658407738814,2658407738841) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (31591915/33554432:ℚ) (9088982926505,9088982926514) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (14814699/33554432:ℚ) (2736830335577,2736830335604) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw151,pw26,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw160.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw127.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_101000010 : Fin 3 → ℚ := ![(8815125/16777216:ℚ), (376683/1048576:ℚ), (-153479/524288:ℚ)]

private def mixed_101000010 : ℚ := (-40415/65536:ℚ)

private def form_101000010 : CornerBilinear := cornerBilinearOf 0 shift_101000010 mixed_101000010

private theorem check_101000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000010) (cross:=mixed_101000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000010) (ps:=profiles) box_101000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw15,pw55,pw14] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_101000011 : RayRectangle := box_10100001.half false true

private def pw162 := cornerPower qLo qHi (7575477/33554432:ℚ) (945312680688,945312680706) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (11769781/33554432:ℚ) (1900515293718,1900515293743) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (30173259/33554432:ℚ) (8450635530392,8450635530404) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (17590347/33554432:ℚ) (3592997161793,3592997161821) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw13,pw26,![pw162,pw163,pw164,pw165]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000011 : Fin 3 → ℚ := ![(9055263/16777216:ℚ), (208353/524288:ℚ), (-148421/524288:ℚ)]

private def mixed_101000011 : ℚ := (-38729/65536:ℚ)

private def form_101000011 : CornerBilinear := cornerBilinearOf 0 shift_101000011 mixed_101000011

private theorem check_101000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000011) (cross:=mixed_101000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000011) (ps:=profiles) box_101000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt30 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw56,pw102,pw15] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_10100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100001 :=
  adaptiveCornerCheck_split box_10100001 false check_101000010 check_101000011

private theorem check_1010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010000 :=
  adaptiveCornerCheck_split box_1010000 true check_10100000 check_10100001

private def box_1010001 : RayRectangle := box_101000.half true true

private def box_10100010 : RayRectangle := box_1010001.half false false

private def box_101000100 : RayRectangle := box_10100010.half true false

private def box_1010001000 : RayRectangle := box_101000100.half false false

private def box_10100010000 : RayRectangle := box_1010001000.half true false

private def box_101000100000 : RayRectangle := box_10100010000.half false false

private theorem check_101000100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000100000 :=
  adaptiveCornerCheck_omitted (r:=box_101000100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3169748692871,3169748692899),
    (6666666666663,6666666666715),
    (6419674209098,6419674209153)⟩,⟨(446386514298,446386514310),
    (2962962962958,2962962963027),
    (3376097236044,3376097236114)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101000100001 : RayRectangle := box_10100010000.half false true

private def pw166 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (2478037/16777216:ℚ) (482515150241,482515150254) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (8245205/16777216:ℚ) (3243469698805,3243469698832) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16396331/16777216:ℚ) (9642570482258,9642570482263) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6434859/16777216:ℚ) (2189620962130,2189620962156) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw166,pw26,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (343931/2097152:ℚ) (569577838661,569577838675) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (999291/2097152:ℚ) (3088449103586,3088449103613) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2080901/2097152:ℚ) (9877458643431,9877458643435) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (770181/2097152:ℚ) (2044007555607,2044007555632) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw166,pw171,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (5268427/33554432:ℚ) (531595022905,531595022919) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (15754187/33554432:ℚ) (3016972758670,3016972758698) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (32480309/33554432:ℚ) (9497403574995,9497403575001) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13605941/33554432:ℚ) (2391447917625,2391447917651) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw176,pw26,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (1456241/8388608:ℚ) (623310915998,623310916012) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (3815537/8388608:ℚ) (2868996865580,2868996865607) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (8243087/8388608:ℚ) (9726447757896,9726447757901) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (3262351/8388608:ℚ) (2238272841658,2238272841684) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw176,pw171,![pw181,pw182,pw183,pw184]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-15/32:ℚ) (-7/16:ℚ) pw103.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-15/32:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw39.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000100001 : Fin 3 → ℚ := ![(9906035/16777216:ℚ), (250795/524288:ℚ), (-168259/524288:ℚ)]

private def mixed_101000100001 : ℚ := (-9715/16384:ℚ)

private def form_101000100001 : CornerBilinear := cornerBilinearOf 0 shift_101000100001 mixed_101000100001

private theorem check_101000100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000100001) (cross:=mixed_101000100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000100001) (ps:=profiles) box_101000100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw14,pw55,pw64] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_10100010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010000 :=
  adaptiveCornerCheck_split box_10100010000 false check_101000100000 check_101000100001

private def box_10100010001 : RayRectangle := box_1010001000.half true true

private theorem check_10100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010001 :=
  adaptiveCornerCheck_omitted (r:=box_10100010001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001000 :=
  adaptiveCornerCheck_split box_1010001000 true check_10100010000 check_10100010001

private def box_1010001001 : RayRectangle := box_101000100.half false true

private def box_10100010010 : RayRectangle := box_1010001001.half true false

private def pw185 := cornerPower qLo qHi (6492073/33554432:ℚ) (740185976926,740185976942) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (13832105/33554432:ℚ) (2454758502326,2454758502353) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (32305239/33554432:ℚ) (9416395231222,9416395231228) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (14479447/33554432:ℚ) (2639319644648,2639319644675) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw151,pw171,![pw185,pw186,pw187,pw188]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw160.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100010010 : Fin 3 → ℚ := ![(1320199/16777216:ℚ), (-362479/524288:ℚ), (758373/262144:ℚ)]

private def mixed_10100010010 : ℚ := (221285/32768:ℚ)

private def form_10100010010 : CornerBilinear := cornerBilinearOf 0 shift_10100010010 mixed_10100010010

private theorem check_10100010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100010010) (cross:=mixed_10100010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100010010) (ps:=profiles) box_10100010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt33 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw14,pw55,pw56] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10100010011 : RayRectangle := box_1010001001.half true true

private def pw189 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (3196643/16777216:ℚ) (722414031504,722414031520) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (7390947/16777216:ℚ) (2727231188958,2727231188985) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (16726301/16777216:ℚ) (9951942737898,9951942737902) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (6240541/16777216:ℚ) (2085750337364,2085750337389) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw176,pw189,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (3539445/16777216:ℚ) (848997766826,848997766843) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (6685173/16777216:ℚ) (2326148845775,2326148845800) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (16383499/16777216:ℚ) (9630612440784,9630612440790) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (6946315/16777216:ℚ) (2471804774085,2471804774112) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw151,pw189,![pw194,pw195,pw196,pw197]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw74.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100010011 : Fin 3 → ℚ := ![(305357/524288:ℚ), (236971/524288:ℚ), (-173499/524288:ℚ)]

private def mixed_10100010011 : ℚ := (-18495/32768:ℚ)

private def form_10100010011 : CornerBilinear := cornerBilinearOf 0 shift_10100010011 mixed_10100010011

private theorem check_10100010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100010011) (cross:=mixed_10100010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100010011) (ps:=profiles) box_10100010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt40 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw56,pw55,pw103] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001001 :=
  adaptiveCornerCheck_split box_1010001001 true check_10100010010 check_10100010011

private theorem check_101000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000100 :=
  adaptiveCornerCheck_split box_101000100 false check_1010001000 check_1010001001

private def box_101000101 : RayRectangle := box_10100010.half true true

private def box_1010001010 : RayRectangle := box_101000101.half false false

private theorem check_1010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001010 :=
  adaptiveCornerCheck_omitted (r:=box_1010001010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1010001011 : RayRectangle := box_101000101.half false true

private def box_10100010110 : RayRectangle := box_1010001011.half true false

private def box_101000101100 : RayRectangle := box_10100010110.half false false

private theorem check_101000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000101100 :=
  adaptiveCornerCheck_omitted (r:=box_101000101100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2546421912146,2546421912172),
    (6165745954114,6165745954171),
    (5904169184603,5904169184663)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101000101101 : RayRectangle := box_10100010110.half false true

private def box_1010001011010 : RayRectangle := box_101000101101.half true false

private def pw198 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (6732247/33554432:ℚ) (784054490796,784054490813) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (14072279/33554432:ℚ) (2522657009145,2522657009171) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (33113641/33554432:ℚ) (9792591334872,9792591334876) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (13190697/33554432:ℚ) (2276805867554,2276805867580) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw198,pw189,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (13/64:ℚ) (799522910413,799522910430) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1756281/8388608:ℚ) (838800090136,838800090153) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3460217/8388608:ℚ) (2457223819250,2457223819276) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (8336263/8388608:ℚ) (9901278837815,9901278837819) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3224455/8388608:ℚ) (2197203827133,2197203827159) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw198,pw203,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (7376275/33554432:ℚ) (906218441706,906218441724) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (13143443/33554432:ℚ) (2263891881363,2263891881389) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32993901/33554432:ℚ) (9736526680717,9736526680721) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (13595245/33554432:ℚ) (2388468901521,2388468901547) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw151,pw203,![pw208,pw209,pw210,pw211]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-13/32:ℚ) (-3/8:ℚ) pw160.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-13/32:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw212 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (13/64:ℚ) pw161.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((13/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010001011010 : Fin 3 → ℚ := ![(4878191/8388608:ℚ), (231741/524288:ℚ), (-89337/262144:ℚ)]

private def mixed_1010001011010 : ℚ := (-1127/2048:ℚ)

private def form_1010001011010 : CornerBilinear := cornerBilinearOf 0 shift_1010001011010 mixed_1010001011010

private theorem check_1010001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010001011010) (cross:=mixed_1010001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010001011010) (ps:=profiles) box_1010001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw103,pw55,pw103] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_1010001011011 : RayRectangle := box_101000101101.half true true

private def box_10100010110110 : RayRectangle := box_1010001011011.half false false

private theorem check_10100010110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010110110 :=
  adaptiveCornerCheck_omitted (r:=box_10100010110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2325872551396,2325872551422),
    (5904169184603,5904169184663),
    (5770253977045,5770253977105)⟩,⟨(848807304047,848807304064),
    (3936112789734,3936112789804),
    (4110497302741,4110497302810)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100010110111 : RayRectangle := box_1010001011011.half false true

private def pw213 := cornerPower qLo qHi (25/64:ℚ) (2254005459782,2254005459808) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (7199731/33554432:ℚ) (872082910751,872082910768) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (13491187/33554432:ℚ) (2359558597404,2359558597430) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (33170445/33554432:ℚ) (9819229628227,9819229628232) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (13247501/33554432:ℚ) (2292365613671,2292365613696) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw213,pw203,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (3748725/16777216:ℚ) (929926982133,929926982151) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (6632309/16777216:ℚ) (2297061965574,2297061965600) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (16698507/16777216:ℚ) (9925744816668,9925744816672) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (6474891/16777216:ℚ) (2211250389197,2211250389223) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw213,pw218,![pw219,pw220,pw221,pw222]⟩

private def pw223 := cornerPower qLo qHi (959527/4194304:ℚ) (965314289358,965314289376) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1614887/4194304:ℚ) (2202951240646,2202951240672) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (4152281/4194304:ℚ) (9841667581779,9841667581783) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (1661913/4194304:ℚ) (2305490089132,2305490089157) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw151,pw218,![pw223,pw224,pw225,pw226]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-25/64:ℚ) (-3/8:ℚ) pw160.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-25/64:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (13/64:ℚ) (7/32:ℚ) pw227.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((13/64:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(13/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100010110111 : Fin 3 → ℚ := ![(4878191/8388608:ℚ), (57243/131072:ℚ), (-91125/262144:ℚ)]

private def mixed_10100010110111 : ℚ := (-1111/2048:ℚ)

private def form_10100010110111 : CornerBilinear := cornerBilinearOf 0 shift_10100010110111 mixed_10100010110111

private theorem check_10100010110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100010110111) (cross:=mixed_10100010110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100010110111) (ps:=profiles) box_10100010110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt44 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw64,pw55,pw64] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_1010001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001011011 :=
  adaptiveCornerCheck_split box_1010001011011 false check_10100010110110 check_10100010110111

private theorem check_101000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000101101 :=
  adaptiveCornerCheck_split box_101000101101 true check_1010001011010 check_1010001011011

private theorem check_10100010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010110 :=
  adaptiveCornerCheck_split box_10100010110 false check_101000101100 check_101000101101

private def box_10100010111 : RayRectangle := box_1010001011.half true true

private theorem check_10100010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010111 :=
  adaptiveCornerCheck_omitted (r:=box_10100010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001011 :=
  adaptiveCornerCheck_split box_1010001011 true check_10100010110 check_10100010111

private theorem check_101000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000101 :=
  adaptiveCornerCheck_split box_101000101 false check_1010001010 check_1010001011

private theorem check_10100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100010 :=
  adaptiveCornerCheck_split box_10100010 true check_101000100 check_101000101

private def box_10100011 : RayRectangle := box_1010001.half false true

private def box_101000110 : RayRectangle := box_10100011.half true false

private def pw228 := cornerPower qLo qHi (8806029/33554432:ℚ) (1200009500118,1200009500139) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (10903181/33554432:ℚ) (1683552194780,1683552194803) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (31039859/33554432:ℚ) (8838538906404,8838538906414) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16359795/33554432:ℚ) (3202845757517,3202845757545) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw189,![pw228,pw229,pw230,pw231]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw39.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw232 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw233 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_101000110 : Fin 3 → ℚ := ![(10059463/16777216:ℚ), (647731/1048576:ℚ), (-399471/524288:ℚ)]

private def mixed_101000110 : ℚ := (-308483/131072:ℚ)

private def form_101000110 : CornerBilinear := cornerBilinearOf 0 shift_101000110 mixed_101000110

private theorem check_101000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000110) (cross:=mixed_101000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000110) (ps:=profiles) box_101000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt41 pt34 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw103,pw55,pw233] (by decide +kernel) (gx:=gap19Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_101000111 : RayRectangle := box_10100011.half true true

private def box_1010001110 : RayRectangle := box_101000111.half false false

private def box_10100011100 : RayRectangle := box_1010001110.half true false

private def pw234 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (8044579/33554432:ℚ) (1039758415947,1039758415966) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (12238883/33554432:ℚ) (2021964717200,2021964717225) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (31801309/33554432:ℚ) (9184650089675,9184650089684) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (15024093/33554432:ℚ) (2798394282780,2798394282807) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw234,pw189,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (8449559/33554432:ℚ) (1123934076024,1123934076044) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (11595287/33554432:ℚ) (1856051011031,1856051011055) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (32444905/33554432:ℚ) (9481000791050,9481000791056) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (14619113/33554432:ℚ) (2679783903588,2679783903615) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw234,pw218,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw243.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw161.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100011100 : Fin 3 → ℚ := ![(140923/4194304:ℚ), (-1071189/1048576:ℚ), (540519/262144:ℚ)]

private def mixed_10100011100 : ℚ := (96173/16384:ℚ)

private def form_10100011100 : CornerBilinear := cornerBilinearOf 0 shift_10100011100 mixed_10100011100

private theorem check_10100011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100011100) (cross:=mixed_10100011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100011100) (ps:=profiles) box_10100011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt47 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw64,pw55,pw56] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_10100011101 : RayRectangle := box_1010001110.half true true

private def box_101000111010 : RayRectangle := box_10100011101.half false false

private def box_1010001110100 : RayRectangle := box_101000111010.half true false

private def pw244 := cornerPower qLo qHi (15/64:ℚ) (1003074095170,1003074095188) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (7978649/33554432:ℚ) (1026284689460,1026284689479) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (12697241/33554432:ℚ) (2143293209756,2143293209782) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (33440103/33554432:ℚ) (9946049896406,9946049896409) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (12992871/33554432:ℚ) (2222923406445,2222923406471) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw151,pw244,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2009911/8388608:ℚ) (1038747634329,1038747634348) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (3058487/8388608:ℚ) (2020672645204,2020672645228) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (8213705/8388608:ℚ) (9671555449467,9671555449472) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (3495113/8388608:ℚ) (2496616304025,2496616304051) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw249,pw218,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (8346471/33554432:ℚ) (1102278050141,1102278050161) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (12016487/33554432:ℚ) (1964040848865,1964040848889) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (33072281/33554432:ℚ) (9773212328560,9773212328564) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (13673625/33554432:ℚ) (2410330802559,2410330802585) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw249,pw244,![pw254,pw255,pw256,pw257]⟩

private def pw258 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-11/32:ℚ) pw258.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap32Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (15/64:ℚ) pw145.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((15/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010001110100 : Fin 3 → ℚ := ![(4856059/8388608:ℚ), (27797/65536:ℚ), (-93017/262144:ℚ)]

private def mixed_1010001110100 : ℚ := (-2197/4096:ℚ)

private def form_1010001110100 : CornerBilinear := cornerBilinearOf 0 shift_1010001110100 mixed_1010001110100

private theorem check_1010001110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010001110100) (cross:=mixed_1010001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010001110100) (ps:=profiles) box_1010001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw64,pw55,pw103] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_1010001110101 : RayRectangle := box_101000111010.half true true

private def box_10100011101010 : RayRectangle := box_1010001110101.half false false

private theorem check_10100011101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100011101010 :=
  adaptiveCornerCheck_omitted (r:=box_10100011101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2043448135087,2043448135112),
    (5634096291049,5634096291111),
    (5495562684031,5495562684094)⟩,⟨(1056582897622,1056582897641),
    (4279782806063,4279782806133),
    (4444444444440,4444444444509)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100011101011 : RayRectangle := box_1010001110101.half false true

private def pw259 := cornerPower qLo qHi (23/64:ℚ) (1974967839573,1974967839597) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (8161569/33554432:ℚ) (1063826222674,1063826222693) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (12355873/33554432:ℚ) (2052683954572,2052683954597) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (33257183/33554432:ℚ) (9859957003454,9859957003458) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (13334239/33554432:ℚ) (2316200246016,2316200246042) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw259,pw244,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (8468603/33554432:ℚ) (1127951707213,1127951707233) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (12138619/33554432:ℚ) (1995773675651,1995773675675) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (33474437/33554432:ℚ) (9962240267452,9962240267455) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (13027205/33554432:ℚ) (2232240880154,2232240880180) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw259,pw13,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (8655681/33554432:ℚ) (1167699132068,1167699132088) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (11801409/33554432:ℚ) (1908616221984,1908616222009) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (33287359/33554432:ℚ) (9874140569929,9874140569933) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (13364415/33554432:ℚ) (2324513591035,2324513591060) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw249,pw13,![pw268,pw269,pw270,pw271]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-23/64:ℚ) (-11/32:ℚ) pw258.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-23/64:ℚ):ℝ) ((-11/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw272 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (15/64:ℚ) (1/4:ℚ) pw272.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((15/64:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw272 (B:=(15/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100011101011 : Fin 3 → ℚ := ![(9719131/16777216:ℚ), (54941/131072:ℚ), (-47469/131072:ℚ)]

private def mixed_10100011101011 : ℚ := (-17/32:ℚ)

private def form_10100011101011 : CornerBilinear := cornerBilinearOf 0 shift_10100011101011 mixed_10100011101011

private theorem check_10100011101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100011101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100011101011) (cross:=mixed_10100011101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100011101011) (ps:=profiles) box_10100011101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw160,pw55,pw103] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_1010001110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001110101 :=
  adaptiveCornerCheck_split box_1010001110101 false check_10100011101010 check_10100011101011

private theorem check_101000111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000111010 :=
  adaptiveCornerCheck_split box_101000111010 true check_1010001110100 check_1010001110101

private def box_101000111011 : RayRectangle := box_10100011101.half false true

private def pw273 := cornerPower qLo qHi (1129489/4194304:ℚ) (1250038521440,1250038521461) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1391633/4194304:ℚ) (1740158060550,1740158060574) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (4113391/4194304:ℚ) (9695972122166,9695972122171) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1754095/4194304:ℚ) (2511437813933,2511437813960) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw234,pw13,![pw273,pw274,pw275,pw276]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-11/32:ℚ) (-5/16:ℚ) pw243.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-11/32:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (1/4:ℚ) pw145.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101000111011 : Fin 3 → ℚ := ![(3127549/8388608:ℚ), (-93415/524288:ℚ), (234775/524288:ℚ)]

private def mixed_101000111011 : ℚ := (7421/4096:ℚ)

private def form_101000111011 : CornerBilinear := cornerBilinearOf 0 shift_101000111011 mixed_101000111011

private theorem check_101000111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000111011) (cross:=mixed_101000111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000111011) (ps:=profiles) box_101000111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt56 pt50 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw160,pw55,pw103] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_10100011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100011101 :=
  adaptiveCornerCheck_split box_10100011101 false check_101000111010 check_101000111011

private theorem check_1010001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001110 :=
  adaptiveCornerCheck_split box_1010001110 true check_10100011100 check_10100011101

private def box_1010001111 : RayRectangle := box_101000111.half false true

private def pw277 := cornerPower qLo qHi (10072981/33554432:ℚ) (1484948773685,1484948773707) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (31870059/33554432:ℚ) (9216140893761,9216140893769) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (15092843/33554432:ℚ) (2818717517604,2818717517631) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw277,pw277,pw278,pw279]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap38Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw161.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010001111 : Fin 3 → ℚ := ![(12033671/16777216:ℚ), (1113983/1048576:ℚ), (-330213/262144:ℚ)]

private def mixed_1010001111 : ℚ := (-275619/65536:ℚ)

private def form_1010001111 : CornerBilinear := cornerBilinearOf 0 shift_1010001111 mixed_1010001111

private theorem check_1010001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010001111) (cross:=mixed_1010001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010001111) (ps:=profiles) box_1010001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt57 pt48 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw160,pw55,pw14] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_101000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000111 :=
  adaptiveCornerCheck_split box_101000111 false check_1010001110 check_1010001111

private theorem check_10100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100011 :=
  adaptiveCornerCheck_split box_10100011 true check_101000110 check_101000111

private theorem check_1010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010001 :=
  adaptiveCornerCheck_split box_1010001 false check_10100010 check_10100011

private theorem check_101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_split box_101000 true check_1010000 check_1010001

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private theorem check_1010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_omitted (r:=box_1010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def box_101001100 : RayRectangle := box_10100110.half false false

private def box_1010011000 : RayRectangle := box_101001100.half true false

private def box_10100110000 : RayRectangle := box_1010011000.half true false

private def box_101001100000 : RayRectangle := box_10100110000.half false false

private theorem check_101001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001100000 :=
  adaptiveCornerCheck_omitted (r:=box_101001100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1974967839573,1974967839597),
    (5634096291049,5634096291111),
    (5354505562457,5354505562521)⟩,⟨(1223172958066,1223172958086),
    (4444444444440,4444444444509),
    (4761456152524,4761456152591)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101001100001 : RayRectangle := box_10100110000.half false true

private def box_1010011000010 : RayRectangle := box_101001100001.half true false

private def pw280 := cornerPower qLo qHi (17/64:ℚ) (1223172958066,1223172958086) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2241805/8388608:ℚ) (1235010257358,1235010257378) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2897165/8388608:ℚ) (1854369995372,1854369995396) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8375027/8388608:ℚ) (9974351905934,9974351905937) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (3263219/8388608:ℚ) (2239216804394,2239216804420) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw249,pw280,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (9351777/33554432:ℚ) (1320001558292,1320001558313) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (10924641/33554432:ℚ) (1688807185381,1688807185405) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (33115551/33554432:ℚ) (9793486597344,9793486597348) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (13716895/33554432:ℚ) (2422431223357,2422431223383) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw234,pw280,![pw285,pw286,pw287,pw288]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (17/64:ℚ) pw27.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((17/64:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011000010 : Fin 3 → ℚ := ![(4842497/8388608:ℚ), (213273/524288:ℚ), (-96981/262144:ℚ)]

private def mixed_1010011000010 : ℚ := (-2163/4096:ℚ)

private def form_1010011000010 : CornerBilinear := cornerBilinearOf 0 shift_1010011000010 mixed_1010011000010

private theorem check_1010011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011000010) (cross:=mixed_1010011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011000010) (ps:=profiles) box_1010011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt59 pt57 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw232,pw160,pw55,pw103] (by decide +kernel) (gx:=gap35Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_1010011000011 : RayRectangle := box_101001100001.half true true

private def box_10100110000110 : RayRectangle := box_1010011000011.half false false

private theorem check_10100110000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110000110 :=
  adaptiveCornerCheck_omitted (r:=box_10100110000110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1774751145532,1774751145556),
    (5354505562457,5354505562521),
    (5210760961746,5210760961811)⟩,⟨(1280681587941,1280681587962),
    (4604886430369,4604886430437),
    (4761456152524,4761456152591)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100110000111 : RayRectangle := box_1010011000011.half false true

private def pw289 := cornerPower qLo qHi (21/64:ℚ) (1709780940572,1709780940595) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (1144809/4194304:ℚ) (1277018116715,1277018116736) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1406953/4194304:ℚ) (1770618469257,1770618469281) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (4163607/4194304:ℚ) (9884249351913,9884249351917) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1673239/4194304:ℚ) (2330442615069,2330442615095) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw289,pw280,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (4737215/16777216:ℚ) (1347546207810,1347546207831) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (5523647/16777216:ℚ) (1718957485260,1718957485284) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (16758593/16777216:ℚ) (9982412354771,9982412354774) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (6534977/16777216:ℚ) (2243862086188,2243862086213) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw289,pw294,![pw295,pw296,pw297,pw298]⟩

private def pw299 := cornerPower qLo qHi (9669885/33554432:ℚ) (1391872514569,1391872514590) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (10718461/33554432:ℚ) (1638569670611,1638569670634) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33321731/33554432:ℚ) (9890305539217,9890305539220) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (13398787/33554432:ℚ) (2333996299162,2333996299188) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw234,pw294,![pw299,pw300,pw301,pw302]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-21/64:ℚ) (-5/16:ℚ) pw243.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-21/64:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw303 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (17/64:ℚ) (9/32:ℚ) pw303.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((17/64:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110000111 : Fin 3 → ℚ := ![(9698175/16777216:ℚ), (105389/262144:ℚ), (-24741/65536:ℚ)]

private def mixed_10100110000111 : ℚ := (-1075/2048:ℚ)

private def form_10100110000111 : CornerBilinear := cornerBilinearOf 0 shift_10100110000111 mixed_10100110000111

private theorem check_10100110000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110000111) (cross:=mixed_10100110000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110000111) (ps:=profiles) box_10100110000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw258,pw55,pw103] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_1010011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011000011 :=
  adaptiveCornerCheck_split box_1010011000011 false check_10100110000110 check_10100110000111

private theorem check_101001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001100001 :=
  adaptiveCornerCheck_split box_101001100001 true check_1010011000010 check_1010011000011

private theorem check_10100110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110000 :=
  adaptiveCornerCheck_split box_10100110000 false check_101001100000 check_101001100001

private def box_10100110001 : RayRectangle := box_1010011000.half true true

private theorem check_10100110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110001 :=
  adaptiveCornerCheck_omitted (r:=box_10100110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011000 :=
  adaptiveCornerCheck_split box_1010011000 true check_10100110000 check_10100110001

private def box_1010011001 : RayRectangle := box_101001100.half true true

private theorem check_1010011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011001 :=
  adaptiveCornerCheck_omitted (r:=box_1010011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_split box_101001100 true check_1010011000 check_1010011001

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def box_10100110100 : RayRectangle := box_1010011010.half false false

private def box_101001101000 : RayRectangle := box_10100110100.half true false

private def pw304 := cornerPower qLo qHi (9440695/33554432:ℚ) (1339949288053,1339949288074) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (10489271/33554432:ℚ) (1583385520166,1583385520189) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (32502345/33554432:ℚ) (9507618205396,9507618205402) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (14676553/33554432:ℚ) (2696491374095,2696491374121) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw294,pw13,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower qLo qHi (10067115/33554432:ℚ) (1483578395226,1483578395248) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (32924501/33554432:ℚ) (9704086631036,9704086631041) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (14050133/33554432:ℚ) (2516367625798,2516367625824) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw294,pw294,![pw308,pw308,pw309,pw310]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw232.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw27.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101000 : Fin 3 → ℚ := ![(4080509/8388608:ℚ), (59081/524288:ℚ), (-34155/524288:ℚ)]

private def mixed_101001101000 : ℚ := (7553/16384:ℚ)

private def form_101001101000 : CornerBilinear := cornerBilinearOf 0 shift_101001101000 mixed_101001101000

private theorem check_101001101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101000) (cross:=mixed_101001101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101000) (ps:=profiles) box_101001101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt63 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw258,pw55,pw103] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_101001101001 : RayRectangle := box_10100110100.half true true

private def box_1010011010010 : RayRectangle := box_101001101001.half false false

private def box_10100110100100 : RayRectangle := box_1010011010010.half true false

private def pw311 := cornerPower qLo qHi (19/64:ℚ) (1458978784957,1458978784979) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (9990191/33554432:ℚ) (1465651148052,1465651148074) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (10514479/33554432:ℚ) (1589420888781,1589420888804) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (33525713/33554432:ℚ) (9986437814850,9986437814853) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (13078481/33554432:ℚ) (2246182792652,2246182792677) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw234,pw311,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (4933717/16777216:ℚ) (1437209434005,1437209434027) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (5195861/16777216:ℚ) (1560110035199,1560110035221) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (16562091/16777216:ℚ) (9797532529162,9797532529167) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (6862763/16777216:ℚ) (2424847550104,2424847550130) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw311,pw294,![pw316,pw317,pw318,pw319]⟩

private def pw320 := cornerPower qLo qHi (10189885/33554432:ℚ) (1512356383644,1512356383666) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (33326019/33554432:ℚ) (9892322847482,9892322847485) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (13403075/33554432:ℚ) (2335180292055,2335180292081) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw311,pw311,![pw320,pw320,pw321,pw322]⟩

private def pw323 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-19/64:ℚ) pw323.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-19/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw323 (B:=(19/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (19/64:ℚ) pw232.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((19/64:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110100100 : Fin 3 → ℚ := ![(9694059/16777216:ℚ), (103205/262144:ℚ), (-50531/131072:ℚ)]

private def mixed_10100110100100 : ℚ := (-2145/4096:ℚ)

private def form_10100110100100 : CornerBilinear := cornerBilinearOf 0 shift_10100110100100 mixed_10100110100100

private theorem check_10100110100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110100100) (cross:=mixed_10100110100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110100100) (ps:=profiles) box_10100110100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt66 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw258,pw55,pw103] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_10100110100101 : RayRectangle := box_1010011010010.half true true

private theorem check_10100110100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110100101 :=
  adaptiveCornerCheck_omitted (r:=box_10100110100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1520298809160,1520298809182),
    (5064145854069,5064145854135),
    (4914454854596,4914454854663)⟩,⟨(1520298809160,1520298809182),
    (4914454854596,4914454854663),
    (5064145854069,5064145854135)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011010010 :=
  adaptiveCornerCheck_split box_1010011010010 true check_10100110100100 check_10100110100101

private def box_1010011010011 : RayRectangle := box_101001101001.half false true

private def pt69 : CornerPoint qLo qHi := ⟨pw311,pw234,![pw313,pw312,pw314,pw315]⟩

private def pt70 : CornerPoint qLo qHi := ⟨pw294,pw234,![pw300,pw299,pw301,pw302]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-19/64:ℚ) (-9/32:ℚ) pw232.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-19/64:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (5/16:ℚ) pw232.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw232 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011010011 : Fin 3 → ℚ := ![(9674719/16777216:ℚ), (25293/65536:ℚ), (-51119/131072:ℚ)]

private def mixed_1010011010011 : ℚ := (-4301/8192:ℚ)

private def form_1010011010011 : CornerBilinear := cornerBilinearOf 0 shift_1010011010011 mixed_1010011010011

private theorem check_1010011010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010011) (cross:=mixed_1010011010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010011) (ps:=profiles) box_1010011010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt65 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw243,pw55,pw103] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_101001101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001101001 :=
  adaptiveCornerCheck_split box_101001101001 false check_1010011010010 check_1010011010011

private theorem check_10100110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110100 :=
  adaptiveCornerCheck_split box_10100110100 true check_101001101000 check_101001101001

private def box_10100110101 : RayRectangle := box_1010011010.half false true

private def pt71 : CornerPoint qLo qHi := ⟨pw13,pw234,![pw274,pw273,pw275,pw276]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw27.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110101 : Fin 3 → ℚ := ![(-1079577/16777216:ℚ), (-489365/262144:ℚ), (1729957/1048576:ℚ)]

private def mixed_10100110101 : ℚ := (217683/32768:ℚ)

private def form_10100110101 : CornerBilinear := cornerBilinearOf 0 shift_10100110101 mixed_10100110101

private theorem check_10100110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110101) (cross:=mixed_10100110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110101) (ps:=profiles) box_10100110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt70 pt58 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw258,pw55,pw56] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_1010011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_split box_1010011010 false check_10100110100 check_10100110101

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private theorem check_10100110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_omitted (r:=box_10100110110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private def box_101001101110 : RayRectangle := box_10100110111.half true false

private def box_1010011011100 : RayRectangle := box_101001101110.half false false

private def box_10100110111000 : RayRectangle := box_1010011011100.half true false

private def pt72 : CornerPoint qLo qHi := ⟨pw294,pw289,![pw296,pw295,pw297,pw298]⟩

private def pt73 : CornerPoint qLo qHi := ⟨pw280,pw234,![pw286,pw285,pw287,pw288]⟩

private def pt74 : CornerPoint qLo qHi := ⟨pw280,pw289,![pw291,pw290,pw292,pw293]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-17/64:ℚ) pw303.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-17/64:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(17/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (21/64:ℚ) pw243.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((21/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100110111000 : Fin 3 → ℚ := ![(9698175/16777216:ℚ), (24741/65536:ℚ), (-105389/262144:ℚ)]

private def mixed_10100110111000 : ℚ := (-1075/2048:ℚ)

private def form_10100110111000 : CornerBilinear := cornerBilinearOf 0 shift_10100110111000 mixed_10100110111000

private theorem check_10100110111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110111000) (cross:=mixed_10100110111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110111000) (ps:=profiles) box_10100110111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw243,pw55,pw103] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_10100110111001 : RayRectangle := box_1010011011100.half true true

private theorem check_10100110111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110111001 :=
  adaptiveCornerCheck_omitted (r:=box_10100110111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1280681587941,1280681587962),
    (4761456152524,4761456152591),
    (4604886430369,4604886430437)⟩,⟨(1774751145532,1774751145556),
    (5210760961746,5210760961811),
    (5354505562457,5354505562521)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011011100 :=
  adaptiveCornerCheck_split box_1010011011100 true check_10100110111000 check_10100110111001

private def box_1010011011101 : RayRectangle := box_101001101110.half false true

private def pt75 : CornerPoint qLo qHi := ⟨pw280,pw249,![pw282,pw281,pw283,pw284]⟩

private def pt76 : CornerPoint qLo qHi := ⟨pw13,pw249,![pw269,pw268,pw270,pw271]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-17/64:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-17/64:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw243.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011011101 : Fin 3 → ℚ := ![(4842497/8388608:ℚ), (96981/262144:ℚ), (-213273/524288:ℚ)]

private def mixed_1010011011101 : ℚ := (-2163/4096:ℚ)

private def form_1010011011101 : CornerBilinear := cornerBilinearOf 0 shift_1010011011101 mixed_1010011011101

private theorem check_1010011011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011011101) (cross:=mixed_1010011011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011011101) (ps:=profiles) box_1010011011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt71 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw232,pw55,pw103] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_101001101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001101110 :=
  adaptiveCornerCheck_split box_101001101110 false check_1010011011100 check_1010011011101

private def box_101001101111 : RayRectangle := box_10100110111.half true true

private theorem check_101001101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001101111 :=
  adaptiveCornerCheck_omitted (r:=box_101001101111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_split box_10100110111 true check_101001101110 check_101001101111

private theorem check_1010011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private theorem check_10100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_omitted (r:=box_10100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half true false

private def pw324 := cornerPower qLo qHi (5412693/16777216:ℚ) (1664552970215,1664552970238) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (3315541/16777216:ℚ) (765462816474,765462816490) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (13461675/16777216:ℚ) (7054148960161,7054148960180) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (11364523/16777216:ℚ) (5393540939006,5393540939031) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw44,pw26,![pw324,pw325,pw326,pw327]⟩

private def gap54Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap54 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100 : Fin 3 → ℚ := ![(4304355/8388608:ℚ), (158139/524288:ℚ), (-34983/131072:ℚ)]

private def mixed_1010100 : ℚ := (-320717/524288:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 0 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt34 pt15 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw258,pw64,pw18,pw84] (by decide +kernel) (gx:=gap6Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half true true

private def box_10101010 : RayRectangle := box_1010101.half false false

private def pw328 := cornerPower qLo qHi (570335/2097152:ℚ) (1269708094060,1269708094081) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (1788961/2097152:ℚ) (7773051880968,7773051880984) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (1264673/2097152:ℚ) (4486011186023,4486011186050) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw26,pw26,![pw328,pw328,pw329,pw330]⟩

private def pt79 : CornerPoint qLo qHi := ⟨pw26,pw13,![pw163,pw162,pw164,pw165]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw39.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010 : Fin 3 → ℚ := ![(8893311/16777216:ℚ), (347093/1048576:ℚ), (-347093/1048576:ℚ)]

private def mixed_10101010 : ℚ := (-146917/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 0 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt58 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw160,pw102,pw146] (by decide +kernel) (gx:=gap2Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half false true

private def pt80 : CornerPoint qLo qHi := ⟨pw44,pw13,![pw71,pw70,pw72,pw73]⟩

private def shift_10101011 : Fin 3 → ℚ := ![(4377183/8388608:ℚ), (555241/2097152:ℚ), (-88173/262144:ℚ)]

private def mixed_10101011 : ℚ := (-158115/262144:ℚ)

private def form_10101011 : CornerBilinear := cornerBilinearOf 0 shift_10101011 mixed_10101011

private theorem check_10101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011) (cross:=mixed_10101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011) (ps:=profiles) box_10101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw232,pw18,pw101] (by decide +kernel) (gx:=gap4Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_1010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 false check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 true check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def pt81 : CornerPoint qLo qHi := ⟨pw189,pw13,![pw229,pw228,pw230,pw231]⟩

private def pt82 : CornerPoint qLo qHi := ⟨pw189,pw234,![pw236,pw235,pw237,pw238]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw161.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000 : Fin 3 → ℚ := ![(12033671/16777216:ℚ), (330213/262144:ℚ), (-1113983/1048576:ℚ)]

private def mixed_1010110000 : ℚ := (-275619/65536:ℚ)

private def form_1010110000 : CornerBilinear := cornerBilinearOf 0 shift_1010110000 mixed_1010110000

private theorem check_1010110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000) (cross:=mixed_1010110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000) (ps:=profiles) box_1010110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt71 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw243,pw55,pw14] (by decide +kernel) (gx:=gap56Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_1010110001 : RayRectangle := box_101011000.half true true

private def box_10101100010 : RayRectangle := box_1010110001.half false false

private def box_101011000100 : RayRectangle := box_10101100010.half true false

private def pw331 := cornerPower qLo qHi (2889207/8388608:ℚ) (1846303276810,1846303276834) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (2102775/8388608:ℚ) (1115836689567,1115836689587) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (8120841/8388608:ℚ) (9498819456452,9498819456458) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (3664393/8388608:ℚ) (2690966165088,2690966165115) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw218,pw234,![pw331,pw332,pw333,pw334]⟩

private def pt84 : CornerPoint qLo qHi := ⟨pw218,pw249,![pw251,pw250,pw252,pw253]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw145.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000100 : Fin 3 → ℚ := ![(4819745/8388608:ℚ), (94137/262144:ℚ), (-214257/524288:ℚ)]

private def mixed_101011000100 : ℚ := (-8775/16384:ℚ)

private def form_101011000100 : CornerBilinear := cornerBilinearOf 0 shift_101011000100 mixed_101011000100

private theorem check_101011000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000100) (cross:=mixed_101011000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000100) (ps:=profiles) box_101011000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt76 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw232,pw55,pw103] (by decide +kernel) (gx:=gap57Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_101011000101 : RayRectangle := box_10101100010.half true true

private def box_1010110001010 : RayRectangle := box_101011000101.half false false

private def box_10101100010100 : RayRectangle := box_1010110001010.half true false

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw259,![pw265,pw264,pw266,pw267]⟩

private def pt86 : CornerPoint qLo qHi := ⟨pw244,pw249,![pw255,pw254,pw256,pw257]⟩

private def pt87 : CornerPoint qLo qHi := ⟨pw244,pw259,![pw261,pw260,pw262,pw263]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-15/64:ℚ) pw272.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-15/64:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw272 (B:=(15/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (23/64:ℚ) pw258.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((23/64:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101100010100 : Fin 3 → ℚ := ![(9719131/16777216:ℚ), (47469/131072:ℚ), (-54941/131072:ℚ)]

private def mixed_10101100010100 : ℚ := (-17/32:ℚ)

private def form_10101100010100 : CornerBilinear := cornerBilinearOf 0 shift_10101100010100 mixed_10101100010100

private theorem check_10101100010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101100010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101100010100) (cross:=mixed_10101100010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101100010100) (ps:=profiles) box_10101100010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw232,pw55,pw103] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_10101100010101 : RayRectangle := box_1010110001010.half true true

private theorem check_10101100010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101100010101 :=
  adaptiveCornerCheck_omitted (r:=box_10101100010101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1056582897622,1056582897641),
    (4444444444440,4444444444509),
    (4279782806063,4279782806133)⟩,⟨(2043448135087,2043448135112),
    (5495562684031,5495562684094),
    (5634096291049,5634096291111)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110001010 :=
  adaptiveCornerCheck_split box_1010110001010 true check_10101100010100 check_10101100010101

private def box_1010110001011 : RayRectangle := box_101011000101.half false true

private def pt88 : CornerPoint qLo qHi := ⟨pw244,pw151,![pw246,pw245,pw247,pw248]⟩

private def pt89 : CornerPoint qLo qHi := ⟨pw218,pw151,![pw224,pw223,pw225,pw226]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (-15/64:ℚ) (-7/32:ℚ) pw145.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-15/64:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw145 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (3/8:ℚ) pw258.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw258 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110001011 : Fin 3 → ℚ := ![(4856059/8388608:ℚ), (93017/262144:ℚ), (-27797/65536:ℚ)]

private def mixed_1010110001011 : ℚ := (-2197/4096:ℚ)

private def form_1010110001011 : CornerBilinear := cornerBilinearOf 0 shift_1010110001011 mixed_1010110001011

private theorem check_1010110001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110001011) (cross:=mixed_1010110001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110001011) (ps:=profiles) box_1010110001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt84 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw27,pw55,pw103] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_101011000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011000101 :=
  adaptiveCornerCheck_split box_101011000101 false check_1010110001010 check_1010110001011

private theorem check_10101100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101100010 :=
  adaptiveCornerCheck_split box_10101100010 true check_101011000100 check_101011000101

private def box_10101100011 : RayRectangle := box_1010110001.half false true

private def pt90 : CornerPoint qLo qHi := ⟨pw189,pw151,![pw195,pw194,pw196,pw197]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-3/16:ℚ) pw161.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw243.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101100011 : Fin 3 → ℚ := ![(-25651/524288:ℚ), (-81987/32768:ℚ), (1301943/1048576:ℚ)]

private def mixed_10101100011 : ℚ := (230805/32768:ℚ)

private def form_10101100011 : CornerBilinear := cornerBilinearOf 0 shift_10101100011 mixed_10101100011

private theorem check_10101100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101100011) (cross:=mixed_10101100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101100011) (ps:=profiles) box_10101100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt89 pt82 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw232,pw55,pw56] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_1010110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_split box_1010110001 false check_10101100010 check_10101100011

private theorem check_101011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private def pw335 := cornerPower qLo qHi (14304989/33554432:ℚ) (2589095313246,2589095313272) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (5916381/33554432:ℚ) (638886419570,638886419585) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (31832355/33554432:ℚ) (9198865723730,9198865723738) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (15055139/33554432:ℚ) (2807565091055,2807565091082) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw26,pw151,![pw335,pw336,pw337,pw338]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw39.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011001 : Fin 3 → ℚ := ![(8616823/16777216:ℚ), (159031/524288:ℚ), (-287071/1048576:ℚ)]

private def mixed_101011001 : ℚ := (-68043/131072:ℚ)

private def form_101011001 : CornerBilinear := cornerBilinearOf 0 shift_101011001 mixed_101011001

private theorem check_101011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011001) (cross:=mixed_101011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011001) (ps:=profiles) box_101011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt90 pt79 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw232,pw55,pw233] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private theorem check_10101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private def box_101011010 : RayRectangle := box_10101101.half false false

private def box_1010110100 : RayRectangle := box_101011010.half true false

private def box_10101101000 : RayRectangle := box_1010110100.half false false

private theorem check_10101101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101000 :=
  adaptiveCornerCheck_omitted (r:=box_10101101000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10101101001 : RayRectangle := box_1010110100.half false true

private def box_101011010010 : RayRectangle := box_10101101001.half true false

private def box_1010110100100 : RayRectangle := box_101011010010.half false false

private def box_10101101001000 : RayRectangle := box_1010110100100.half true false

private def pt92 : CornerPoint qLo qHi := ⟨pw218,pw213,![pw220,pw219,pw221,pw222]⟩

private def pt93 : CornerPoint qLo qHi := ⟨pw203,pw151,![pw209,pw208,pw210,pw211]⟩

private def pt94 : CornerPoint qLo qHi := ⟨pw203,pw213,![pw215,pw214,pw216,pw217]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-13/64:ℚ) pw227.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-13/64:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw227 (B:=(13/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (25/64:ℚ) pw160.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((25/64:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101101001000 : Fin 3 → ℚ := ![(4878191/8388608:ℚ), (91125/262144:ℚ), (-57243/131072:ℚ)]

private def mixed_10101101001000 : ℚ := (-1111/2048:ℚ)

private def form_10101101001000 : CornerBilinear := cornerBilinearOf 0 shift_10101101001000 mixed_10101101001000

private theorem check_10101101001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101101001000) (cross:=mixed_10101101001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101101001000) (ps:=profiles) box_10101101001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw27,pw55,pw64] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_10101101001001 : RayRectangle := box_1010110100100.half true true

private theorem check_10101101001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101001001 :=
  adaptiveCornerCheck_omitted (r:=box_10101101001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(848807304047,848807304064),
    (4110497302741,4110497302810),
    (3936112789734,3936112789804)⟩,⟨(2325872551396,2325872551422),
    (5770253977045,5770253977105),
    (5904169184603,5904169184663)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110100100 :=
  adaptiveCornerCheck_split box_1010110100100 true check_10101101001000 check_10101101001001

private def box_1010110100101 : RayRectangle := box_101011010010.half false true

private def pt95 : CornerPoint qLo qHi := ⟨pw203,pw198,![pw205,pw204,pw206,pw207]⟩

private def pt96 : CornerPoint qLo qHi := ⟨pw189,pw198,![pw200,pw199,pw201,pw202]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (-13/64:ℚ) (-3/16:ℚ) pw161.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((-13/64:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw160.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110100101 : Fin 3 → ℚ := ![(4878191/8388608:ℚ), (89337/262144:ℚ), (-231741/524288:ℚ)]

private def mixed_1010110100101 : ℚ := (-1127/2048:ℚ)

private def form_1010110100101 : CornerBilinear := cornerBilinearOf 0 shift_1010110100101 mixed_1010110100101

private theorem check_1010110100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110100101) (cross:=mixed_1010110100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110100101) (ps:=profiles) box_1010110100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt90 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw27,pw55,pw103] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private theorem check_101011010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011010010 :=
  adaptiveCornerCheck_split box_101011010010 false check_1010110100100 check_1010110100101

private def box_101011010011 : RayRectangle := box_10101101001.half true true

private theorem check_101011010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011010011 :=
  adaptiveCornerCheck_omitted (r:=box_101011010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101001 :=
  adaptiveCornerCheck_split box_10101101001 true check_101011010010 check_101011010011

private theorem check_1010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110100 :=
  adaptiveCornerCheck_split box_1010110100 false check_10101101000 check_10101101001

private def box_1010110101 : RayRectangle := box_101011010.half true true

private theorem check_1010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110101 :=
  adaptiveCornerCheck_omitted (r:=box_1010110101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011010 :=
  adaptiveCornerCheck_split box_101011010 true check_1010110100 check_1010110101

private def box_101011011 : RayRectangle := box_10101101.half false true

private def box_1010110110 : RayRectangle := box_101011011.half true false

private def pt97 : CornerPoint qLo qHi := ⟨pw189,pw176,![pw191,pw190,pw192,pw193]⟩

private def pt98 : CornerPoint qLo qHi := ⟨pw26,pw176,![pw178,pw177,pw179,pw180]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw160.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110110 : Fin 3 → ℚ := ![(9749929/16777216:ℚ), (339833/1048576:ℚ), (-237961/524288:ℚ)]

private def mixed_1010110110 : ℚ := (-18825/32768:ℚ)

private def form_1010110110 : CornerBilinear := cornerBilinearOf 0 shift_1010110110 mixed_1010110110

private theorem check_1010110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110110) (cross:=mixed_1010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110110) (ps:=profiles) box_1010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt97 pt91 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw145,pw55,pw56] (by decide +kernel) (gx:=gap64Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private def box_1010110111 : RayRectangle := box_101011011.half true true

private def box_10101101110 : RayRectangle := box_1010110111.half false false

private theorem check_10101101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101110 :=
  adaptiveCornerCheck_omitted (r:=box_10101101110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_10101101111 : RayRectangle := box_1010110111.half false true

private def box_101011011110 : RayRectangle := box_10101101111.half true false

private def pt99 : CornerPoint qLo qHi := ⟨pw171,pw176,![pw182,pw181,pw183,pw184]⟩

private def pt100 : CornerPoint qLo qHi := ⟨pw171,pw166,![pw173,pw172,pw174,pw175]⟩

private def pt101 : CornerPoint qLo qHi := ⟨pw26,pw166,![pw168,pw167,pw169,pw170]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw39.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw103.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw103 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011011110 : Fin 3 → ℚ := ![(9906035/16777216:ℚ), (168259/524288:ℚ), (-250795/524288:ℚ)]

private def mixed_101011011110 : ℚ := (-9715/16384:ℚ)

private def form_101011011110 : CornerBilinear := cornerBilinearOf 0 shift_101011011110 mixed_101011011110

private theorem check_101011011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011011110) (cross:=mixed_101011011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011011110) (ps:=profiles) box_101011011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt100 pt98 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw161,pw55,pw64] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_101011011111 : RayRectangle := box_10101101111.half true true

private theorem check_101011011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011011111 :=
  adaptiveCornerCheck_omitted (r:=box_101011011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (5904169184603,5904169184663),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101111 :=
  adaptiveCornerCheck_split box_10101101111 true check_101011011110 check_101011011111

private theorem check_1010110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110111 :=
  adaptiveCornerCheck_split box_1010110111 false check_10101101110 check_10101101111

private theorem check_101011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011011 :=
  adaptiveCornerCheck_split box_101011011 true check_1010110110 check_1010110111

private theorem check_10101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_split box_10101101 false check_101011010 check_101011011

private theorem check_1010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half false false

private def box_101011100 : RayRectangle := box_10101110.half true false

private def pt102 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw142,pw141,pw143,pw144]⟩

private def pt103 : CornerPoint qLo qHi := ⟨pw38,pw151,![pw153,pw152,pw154,pw155]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw127.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011100 : Fin 3 → ℚ := ![(9536143/16777216:ℚ), (388861/524288:ℚ), (-268463/524288:ℚ)]

private def mixed_101011100 : ℚ := (-158949/65536:ℚ)

private def form_101011100 : CornerBilinear := cornerBilinearOf 0 shift_101011100 mixed_101011100

private theorem check_101011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011100) (cross:=mixed_101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011100) (ps:=profiles) box_101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt91 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw27,pw102,pw15] (by decide +kernel) (gx:=gap73Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_101011101 : RayRectangle := box_10101110.half true true

private def pt104 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw148,pw147,pw149,pw150]⟩

private def pt105 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw109,pw108,pw110,pw111]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw160.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011101 : Fin 3 → ℚ := ![(7853365/16777216:ℚ), (-327401/524288:ℚ), (-256463/1048576:ℚ)]

private def mixed_101011101 : ℚ := (79805/65536:ℚ)

private def form_101011101 : CornerBilinear := cornerBilinearOf 0 shift_101011101 mixed_101011101

private theorem check_101011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011101) (cross:=mixed_101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011101) (ps:=profiles) box_101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw161,pw55,pw14] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private theorem check_10101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101110 :=
  adaptiveCornerCheck_split box_10101110 true check_101011100 check_101011101

private def box_10101111 : RayRectangle := box_1010111.half false true

private def pt106 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw51,pw50,pw52,pw53]⟩

private def gap75Cap : ℚ := 4*(pw91.cert.values.hi)

private theorem gap75 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_uniform pw91 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101111 : Fin 3 → ℚ := ![(8950015/16777216:ℚ), (68753/262144:ℚ), (-1606417/4194304:ℚ)]

private def mixed_10101111 : ℚ := (-177927/262144:ℚ)

private def form_10101111 : CornerBilinear := cornerBilinearOf 0 shift_10101111 mixed_10101111

private theorem check_10101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101111) (cross:=mixed_10101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101111) (ps:=profiles) box_10101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt105 pt80 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw145,pw102,pw146] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_1010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_split box_1010111 false check_10101110 check_10101111

private theorem check_101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private theorem check_101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_omitted (r:=box_101100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private theorem check_101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(1111111111109,1111111111128),
    (0,0),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half false false

private def box_1011100 : RayRectangle := box_101110.half true false

private theorem check_1011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_omitted (r:=box_1011100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half true true

private theorem check_1011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_omitted (r:=box_1011101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 true check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half false true

private def box_1011110 : RayRectangle := box_101111.half true false

private def box_10111100 : RayRectangle := box_1011110.half false false

private def box_101111000 : RayRectangle := box_10111100.half true false

private theorem check_101111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101111000 :=
  adaptiveCornerCheck_omitted (r:=box_101111000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_101111001 : RayRectangle := box_10111100.half true true

private theorem check_101111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101111001 :=
  adaptiveCornerCheck_omitted (r:=box_101111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10111100 :=
  adaptiveCornerCheck_split box_10111100 true check_101111000 check_101111001

private def box_10111101 : RayRectangle := box_1011110.half false true

private def box_101111010 : RayRectangle := box_10111101.half true false

private def box_1011110100 : RayRectangle := box_101111010.half false false

private def pt107 : CornerPoint qLo qHi := ⟨pw38,pw86,![pw105,pw104,pw106,pw107]⟩

private def pt108 : CornerPoint qLo qHi := ⟨pw91,pw3,![pw97,pw96,pw98,pw99]⟩

private def pt109 : CornerPoint qLo qHi := ⟨pw91,pw86,![pw93,pw92,pw94,pw95]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw112.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap78Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1011110100 : Fin 3 → ℚ := ![(10331403/16777216:ℚ), (5261/16384:ℚ), (-1144129/2097152:ℚ)]

private def mixed_1011110100 : ℚ := (-12495/16384:ℚ)

private def form_1011110100 : CornerBilinear := cornerBilinearOf 0 shift_1011110100 mixed_1011110100

private theorem check_1011110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011110100) (cross:=mixed_1011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011110100) (ps:=profiles) box_1011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw39,pw55,pw103] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private def box_1011110101 : RayRectangle := box_101111010.half false true

private def pt110 : CornerPoint qLo qHi := ⟨pw44,pw86,![pw88,pw87,pw89,pw90]⟩

private def gap79Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap79 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1011110101 : Fin 3 → ℚ := ![(10331633/16777216:ℚ), (84291/262144:ℚ), (-1148613/2097152:ℚ)]

private def mixed_1011110101 : ℚ := (-851/1024:ℚ)

private def form_1011110101 : CornerBilinear := cornerBilinearOf 0 shift_1011110101 mixed_1011110101

private theorem check_1011110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011110101) (cross:=mixed_1011110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011110101) (ps:=profiles) box_1011110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt109 pt106 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw40,pw102,pw103] (by decide +kernel) (gx:=gap79Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private theorem check_101111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101111010 :=
  adaptiveCornerCheck_split box_101111010 false check_1011110100 check_1011110101

private def box_101111011 : RayRectangle := box_10111101.half true true

private theorem check_101111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101111011 :=
  adaptiveCornerCheck_omitted (r:=box_101111011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(1339159542896,1339159542917),
    (5634096291049,5634096291111),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10111101 :=
  adaptiveCornerCheck_split box_10111101 true check_101111010 check_101111011

private theorem check_1011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011110 :=
  adaptiveCornerCheck_split box_1011110 false check_10111100 check_10111101

private def box_1011111 : RayRectangle := box_101111.half true true

private theorem check_1011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011111 :=
  adaptiveCornerCheck_omitted (r:=box_1011111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_split box_101111 true check_1011110 check_1011111

private theorem check_10111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 false check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw339 := cornerPower qLo qHi (16847133/33554432:ℚ) (3355377280031,3355377280059) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (69917/33554432:ℚ) (562925182,562925185) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16707299/33554432:ℚ) (3311343059141,3311343059169) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (33484515/33554432:ℚ) (9966994444104,9966994444107) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower qLo qHi (24319899/33554432:ℚ) (6004005265492,6004005265516) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (845925/33554432:ℚ) (29279749679,29279749683) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (17623141/33554432:ℚ) (3603619803589,3603619803616) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (26011749/33554432:ℚ) (6679351712883,6679351712904) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw343,pw344,pw345,pw346]⟩

private def gap80Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap80 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap81 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000 : Fin 3 → ℚ := ![(4304355/8388608:ℚ), (-290019/8388608:ℚ), (-158139/524288:ℚ)]

private def mixed_11000 : ℚ := (-1006675/1048576:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 0 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt80 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw27,pw54,pw55] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw347 := cornerPower qLo qHi (7785847/8388608:ℚ) (8885308652718,8885308652728) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (602761/8388608:ℚ) (154001320425,154001320433) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (4797065/8388608:ℚ) (4123888748957,4123888748985) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw347,pw348,pw349,pw349]⟩

private def shift_11001 : Fin 3 → ℚ := ![(8950015/16777216:ℚ), (-1280601/8388608:ℚ), (-1606417/4194304:ℚ)]

private def mixed_11001 : ℚ := (-63923/131072:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 0 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt106 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw74,pw42,pw84] (by decide +kernel) (gx:=gap80Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw350 := cornerPower qLo qHi (1216661/1048576:ℚ) (12657283613738,12657283613761) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (356203/1048576:ℚ) (1806372753392,1806372753416) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (880491/1048576:ℚ) (7581252872092,7581252872110) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw350,pw351,pw351,pw352]⟩

private def pw353 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(9186721/16777216:ℚ), (-434015/4194304:ℚ), (-7374521/8388608:ℚ)]

private def mixed_1101 : ℚ := (733437/2097152:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 0 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt113 pt17 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw258,pw30,pw353] (by decide +kernel) (gx:=gap15Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pt115 : CornerPoint qLo qHi := ⟨pw44,pw43,![pw47,pw46,pw48,pw49]⟩

private def pw354 := cornerPower qLo qHi (5487681/8388608:ℚ) (5103754300208,5103754300234) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (244801/8388608:ℚ) (36921383564,36921383569) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (7095231/8388608:ℚ) (7668955188030,7668955188047) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3949503/8388608:ℚ) (3030285557888,3030285557915) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw26,pw3,![pw354,pw355,pw356,pw357]⟩

private def pt117 : CornerPoint qLo qHi := ⟨pw26,pw43,![pw45,pw44,pw45,pw13]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110000 : Fin 3 → ℚ := ![(10642549/16777216:ℚ), (1099903/2097152:ℚ), (-613171/1048576:ℚ)]

private def mixed_1110000 : ℚ := (-47651/32768:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 0 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw40,pw55,pw14] (by decide +kernel) (gx:=gap54Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half true true

private theorem check_1110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_omitted (r:=box_1110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw358 := cornerPower qLo qHi (36896563/33554432:ℚ) (11624052072749,11624052072764) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (852173/33554432:ℚ) (29623253630,29623253635) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (30212301/33554432:ℚ) (8467972871635,8467972871648) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw358,pw359,pw360,pw359]⟩

private def pw361 := cornerPower qLo qHi (25203135/33554432:ℚ) (6353259133374,6353259133397) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (37311/33554432:ℚ) (208045659,208045662) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (25128513/33554432:ℚ) (6323470438896,6323470438919) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (16739905/33554432:ℚ) (3321591604039,3321591604066) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (39592021/33554432:ℚ) (12998459518618,12998459518644) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (2351019/33554432:ℚ) (147968984983,147968984990) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (27516843/33554432:ℚ) (7302195277937,7302195277956) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw365,pw366,pw367,pw366]⟩

private def shift_111001 : Fin 3 → ℚ := ![(13581695/16777216:ℚ), (-428053/524288:ℚ), (-889273/1048576:ℚ)]

private def mixed_111001 : ℚ := (556953/1048576:ℚ)

private def form_111001 : CornerBilinear := cornerBilinearOf 0 shift_111001 mixed_111001

private theorem check_111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001) (cross:=mixed_111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001) (ps:=profiles) box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw40,pw18,pw14] (by decide +kernel) (gx:=gap55Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def pw368 := cornerPower qLo qHi (44129815/33554432:ℚ) (15437691195395,15437691195443) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (6201833/33554432:ℚ) (688427522426,688427522441) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (22979049/33554432:ℚ) (5487870929506,5487870929531) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw368,pw369,pw370,pw369]⟩

private def shift_11101 : Fin 3 → ℚ := ![(13305679/16777216:ℚ), (-393551/524288:ℚ), (-7402737/8388608:ℚ)]

private def mixed_11101 : ℚ := (1402459/2097152:ℚ)

private def form_11101 : CornerBilinear := cornerBilinearOf 0 shift_11101 mixed_11101

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101) (cross:=mixed_11101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101) (ps:=profiles) box_11101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt120 pt113 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw140,pw161,pw29,pw30] (by decide +kernel) (gx:=gap76Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw371 := cornerPower qLo qHi (51394343/33554432:ℚ) (19655326312692,19655326312785) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (15714521/33554432:ℚ) (3004942007543,3004942007570) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw371,pw372,pw372,pw372]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_1111 : Fin 3 → ℚ := ![(6935255/16777216:ℚ), (9201/1048576:ℚ), (-5123055/8388608:ℚ)]

private def mixed_1111 : ℚ := (131309/1048576:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 0 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt121 pt114 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw56,pw101,pw29] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitZeroBox101Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ), (0:ℚ)], ![(33/100:ℚ), (33/100:ℚ), (33/100:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (29/80:ℚ), (29/80:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (2871/8000:ℚ), (2871/8000:ℚ), (1/100:ℚ)], ![(359/1200:ℚ), (359/1200:ℚ), (241/600:ℚ), (0:ℚ)], ![(11847/40000:ℚ), (11847/40000:ℚ), (7953/20000:ℚ), (1/100:ℚ)], ![(11/40:ℚ), (97/300:ℚ), (241/600:ℚ), (0:ℚ)], ![(1089/4000:ℚ), (3201/10000:ℚ), (7953/20000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(556501661/1677721600:ℚ), (17485341/52428800:ℚ), (561689027/1677721600:ℚ)], ![(29/80:ℚ), (29/80:ℚ), (11/40:ℚ)], ![(3021715571/8388608000:ℚ), (3041210821/8388608000:ℚ), (290710201/1048576000:ℚ)], ![(241/600:ℚ), (359/1200:ℚ), (359/1200:ℚ)], ![(16729161281/41943040000:ℚ), (1573493409/5242880000:ℚ), (12625931447/41943040000:ℚ)], ![(241/600:ℚ), (97/300:ℚ), (11/40:ℚ)], ![(16734985131/41943040000:ℚ), (6789563877/20971520000:ℚ), (2325785423/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitZeroBox101Ray0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

