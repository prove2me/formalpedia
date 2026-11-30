-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:21.53166+00:00
-- url     : https://prove2.me/submissions/8608fa81-4ea6-4d83-8da3-7b07d87cf26c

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

private theorem rpow_three_halves_le_of_cube_le_sq {z bound : ℝ}
    (hz : 0 ≤ z) (hbound : 0 ≤ bound) (h : z ^ 3 ≤ bound ^ 2) :
    z ^ (3 / 2 : ℝ) ≤ bound := by
  have hpow : (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = z ^ (3 : ℕ) := by
    calc
      (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
          (z ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = z ^ (3 : ℝ) := by rw [← Real.rpow_mul hz]; norm_num
      _ = z ^ (3 : ℕ) := Real.rpow_natCast z 3
  exact (sq_le_sq₀ (Real.rpow_nonneg hz _) hbound).mp (hpow.symm ▸ h)

theorem moment_omitted_residual_nonpos_of_power_bounds {q cap budget : ℝ}
    (x beta lower upper : Fin 3 → ℝ)
    (hq : 3 / 2 ≤ q) (hq' : q ≤ 2)
    (hunit : ∀ j, |x j| ≤ 1) (hnonneg : ∀ j, 0 ≤ lower j)
    (hlower : ∀ j, lower j ≤ |x j|) (hupper : ∀ j, |x j| ≤ upper j)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))
    (hbound : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw (by linarith only [hq])).trans
    rcases hcap with ⟨hunit', hcube⟩ | ⟨hone, hsquare⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hunit' (by norm_num) hq).trans
        (rpow_three_halves_le_of_cube_le_sq hcap₀ hbudget hcube)
    · exact (Real.rpow_le_rpow_of_exponent_le hone hq').trans
        (by simpa only [Real.rpow_two] using hsquare)
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      unfold moment
      have hl := (sq_le_sq₀ (hnonneg j) (abs_nonneg _)).mpr (hlower j)
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by linarith only [hq]) hq'
      exact hl.trans (by simpa only [Real.rpow_two] using hr)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      unfold moment
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hq] : (1 : ℝ) ≤ q)
      exact (by simpa only [Real.rpow_one] using hr : |x j| ^ q ≤ |x j|).trans (hupper j)
  exact sub_nonpos.mpr (hmoment.trans (hbound.trans hsum))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def monotoneRayBounds (r : RayRectangle) (main : Fin 3) : Fin 3 → RatInterval :=
  let unit : RatInterval := ⟨1, 1⟩
  ![![unit, r.horizontal, r.vertical], ![r.horizontal, unit, r.vertical],
    ![r.horizontal, r.vertical, unit]] main

private def minimumMagnitude (r : RatInterval) : ℚ := max 0 (max r.lo (-r.hi))

private def maximumMagnitude (r : RatInterval) : ℚ := max (-r.lo) r.hi

private theorem magnitude_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    0 ≤ (minimumMagnitude r : ℝ) ∧ (minimumMagnitude r : ℝ) ≤ |x| ∧
      |x| ≤ (maximumMagnitude r : ℝ) := by
  unfold minimumMagnitude maximumMagnitude
  push_cast
  refine ⟨le_max_left _ _, max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
    ((neg_le_neg hx.2).trans (neg_le_abs _))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hx.1, le_max_left (-(r.lo : ℝ)) (r.hi : ℝ)]
  · exact hx.2.trans (le_max_right _ _)

private def omittedRayBounds (r : Fin 3 → RatInterval) : RatInterval :=
  ⟨(r 2).lo - (r 0).hi - (r 1).hi, (r 2).hi - (r 0).lo - (r 1).lo⟩

private def monotoneBudget (p : RayProfile) (r : Fin 3 → RatInterval) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * minimumMagnitude (r j) ^ 2
    else p.omittedBeta j * maximumMagnitude (r j)

def OmittedMonotoneValid (r : RayRectangle) (main : Fin 3) (p : RayProfile) : Prop :=
  let ranges := monotoneRayBounds r main
  let cap := maximumMagnitude (omittedRayBounds ranges)
  let budget := monotoneBudget p ranges
  (∀ j, maximumMagnitude (ranges j) ≤ 1) ∧ 0 ≤ budget ∧
    ((cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))

instance (r : RayRectangle) (main : Fin 3) (p : RayProfile) :
    Decidable (OmittedMonotoneValid r main p) := by
  unfold OmittedMonotoneValid
  infer_instance

theorem omitted_residual_nonpos_of_monotone_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} (hq : 3 / 2 ≤ q) (hq' : q ≤ 2) (valid : OmittedMonotoneValid r main p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (monotoneBudget p ranges : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then
        (p.omittedBeta j : ℝ) * (minimumMagnitude (ranges j) : ℝ) ^ 2
      else (p.omittedBeta j : ℝ) * (maximumMagnitude (ranges j) : ℝ) := by
    unfold monotoneBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_power_bounds z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    hq hq'
    (fun j => (magnitude_contains (hcontains j)).2.2.trans (by exact_mod_cast valid.1 j))
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.2.1)
    (by exact_mod_cast valid.2.2) hbudget.le


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
theorem adaptiveCornerCheck_omitted_monotone {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (hq : 3 / 2 ≤ q) (hq' : q ≤ 2) (hm : ps.Forall RayProfile.OmittedCoherent)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ OmittedMonotoneValid r main p)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_monotone_box hq hq' numeric hx hy)
end HlawkaSchatten.Threshold






open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaLowerHigh21MonotoneChart

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)],![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)],![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)]⟩,
  ⟨![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)],![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)]⟩,
  ⟨![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)],![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)],![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)],![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)]⟩,
  ⟨![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)]⟩,
  ⟨![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)]⟩,
  ⟨![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)],![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)]⟩,
  ⟨![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)],![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]⟩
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (7079019/33554432:ℚ) (849022288629,849022288646) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (9698197/33554432:ℚ) (1398337079261,1398337079283) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (57410667/33554432:ℚ) (23425072008185,23425072008322) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7344395/16777216:ℚ) (2700055678633,2700055678660) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (9432821/16777216:ℚ) (4014535178957,4014535178985) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (24121611/16777216:ℚ) (17779807407500,17779807407572) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5802461/8388608:ℚ) (5575488130657,5575488130682) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1608157/8388608:ℚ) (729472618217,729472618233) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2586147/8388608:ℚ) (1548909362338,1548909362360) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (9996765/8388608:ℚ) (13204620749400,13204620749428) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(-769639/16777216:ℚ), (-66223/4194304:ℚ), (-7476841/8388608:ℚ)]

private def mixed_000 : ℚ := (-708015/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 2 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (14510707/33554432:ℚ) (2648356598080,2648356598106) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (19043725/33554432:ℚ) (4074763528751,4074763528778) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (48065139/33554432:ℚ) (17675896097188,17675896097259) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw21,pw23]⟩

private def pw24 := cornerPower qLo qHi (16532385/33554432:ℚ) (3256564870002,3256564870030) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (244831/33554432:ℚ) (4103172803,4103172806) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (50086817/33554432:ℚ) (18868680891145,18868680891229) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (5779997/8388608:ℚ) (5541315025715,5541315025740) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (2608611/8388608:ℚ) (1570287975031,1570287975054) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1585693/8388608:ℚ) (713388206568,713388206584) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (9974301/8388608:ℚ) (13157621933993,13157621934020) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(-220673/8388608:ℚ), (1322545/4194304:ℚ), (-14952053/16777216:ℚ)]

private def mixed_0010 : ℚ := (844085/4194304:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 2 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw31,pw32,pw33] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw34 := cornerPower qLo qHi (19542793/33554432:ℚ) (4245306365693,4245306365720) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (5623031/33554432:ℚ) (589411656323,589411656337) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2765577/33554432:ℚ) (191406856537,191406856545) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (44708617/33554432:ℚ) (15759841905031,15759841905082) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (27762353/33554432:ℚ) (7405727007356,7405727007374) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2596529/33554432:ℚ) (173197366103,173197366111) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (5792079/33554432:ℚ) (617742777128,617742777143) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (36150961/33554432:ℚ) (11253954756588,11253954756600) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(-1373053/8388608:ℚ), (-358205/4194304:ℚ), (-7768823/8388608:ℚ)]

private def mixed_00110 : ℚ := (-1542101/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 2 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw48 := cornerPower qLo qHi (3105167/4194304:ℚ) (6209313860276,6209313860299) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (40561/4194304:ℚ) (6412270156,6412270159) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (5202319/4194304:ℚ) (14068660693400,14068660693435) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw48,pw49,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (6929667/8388608:ℚ) (7387265685498,7387265685516) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1458941/8388608:ℚ) (625143608579,625143608593) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (638211/8388608:ℚ) (168601662097,168601662105) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (9026819/8388608:ℚ) (11232407940648,11232407940660) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw51,pw52,pw53,pw54]⟩

private def gap4Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_001110 : Fin 3 → ℚ := ![(-50547/524288:ℚ), (2016835/4194304:ℚ), (-3885033/4194304:ℚ)]

private def mixed_001110 : ℚ := (699863/1048576:ℚ)

private def form_001110 : CornerBilinear := cornerBilinearOf 2 shift_001110 mixed_001110

private theorem check_001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110) (cross:=mixed_001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110) (ps:=profiles) box_001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt6 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw46,pw45,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw56 := cornerPower qLo qHi (26103081/33554432:ℚ) (6716561079150,6716561079171) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (937257/33554432:ℚ) (34446152462,34446152467) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (3257047/33554432:ℚ) (248056428438,248056428448) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (38685993/33554432:ℚ) (12530165181673,12530165181695) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (30209323/33554432:ℚ) (8466649972236,8466649972249) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3345109/33554432:ℚ) (258770196287,258770196297) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (849195/33554432:ℚ) (29459344051,29459344055) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (34403627/33554432:ℚ) (10404080888683,10404080888688) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw42,pw7,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw65.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_0011110 : Fin 3 → ℚ := ![(-393503/2097152:ℚ), (-71303/262144:ℚ), (-7961381/8388608:ℚ)]

private def mixed_0011110 : ℚ := (-614455/262144:ℚ)

private def form_0011110 : CornerBilinear := cornerBilinearOf 2 shift_0011110 mixed_0011110

private theorem check_0011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110) (cross:=mixed_0011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110) (ps:=profiles) box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw67,pw65,pw68] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw69 := cornerPower qLo qHi (14499053/16777216:ℚ) (7934958631292,7934958631307) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (181011/16777216:ℚ) (7627023776,7627023779) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (18693357/16777216:ℚ) (11869750064333,11869750064349) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw69,pw70,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1889319/2097152:ℚ) (8475438598697,8475438598709) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (54311/2097152:ℚ) (30554364684,30554364689) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (207833/2097152:ℚ) (256349062381,256349062390) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (2151463/2097152:ℚ) (10413563757579,10413563757585) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw72,pw73,pw74,pw75]⟩

private def gap6Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00111110 : Fin 3 → ℚ := ![(323607/524288:ℚ), (-369599/2097152:ℚ), (-15918639/16777216:ℚ)]

private def mixed_00111110 : ℚ := (214137/131072:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 2 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt8 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw76,pw67,pw77] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw78 := cornerPower qLo qHi (922887/1048576:ℚ) (8167922990448,8167922990462) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (60153/1048576:ℚ) (107775114832,107775114838) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (5383/1048576:ℚ) (2350220643,2350220647) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (1119495/1048576:ℚ) (11092979040894,11092979040905) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw42,pw64,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (31617735/33554432:ℚ) (9100759483989,9100759483998) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (160455/33554432:ℚ) (2100188827,2100188830) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1936697/33554432:ℚ) (108824237844,108824237851) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33714887/33554432:ℚ) (10075897757637,10075897757640) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw64,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw87.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw88 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(-105319/262144:ℚ), (-340055/1048576:ℚ), (-8114575/8388608:ℚ)]

private def mixed_001111110 : ℚ := (-854353/131072:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 2 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw87,pw65,pw89] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw90 := cornerPower qLo qHi (7769249/8388608:ℚ) (8855305254158,8855305254168) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (95071/8388608:ℚ) (8245759171,8245759175) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (8817825/8388608:ℚ) (10823024313229,10823024313237) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw90,pw91,pw91,pw92]⟩

private def pw93 := cornerPower qLo qHi (1975667/2097152:ℚ) (9097537475336,9097537475345) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (121485/2097152:ℚ) (109453939617,109453939624) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (9587/2097152:ℚ) (1955561431,1955561434) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2106739/2097152:ℚ) (10072552391708,10072552391712) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw64,pw7,![pw93,pw94,pw95,pw96]⟩

private def gap8Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw97 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def pw98 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011111110 : Fin 3 → ℚ := ![(-352773/1048576:ℚ), (658163/1048576:ℚ), (-16234805/16777216:ℚ)]

private def mixed_0011111110 : ℚ := (143263/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 2 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt12 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw65,pw97,pw98] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def pw99 := cornerPower qLo qHi (4154839/4194304:ℚ) (9851278828504,9851278828508) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (39465/4194304:ℚ) (6139828370,6139828373) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw99,pw100,pw100,pw99]⟩

private def pw101 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_0011111111 : Fin 3 → ℚ := ![(-72433/131072:ℚ), (-572401/1048576:ℚ), (-2057687/2097152:ℚ)]

private def mixed_0011111111 : ℚ := (-1087301/65536:ℚ)

private def form_0011111111 : CornerBilinear := cornerBilinearOf 2 shift_0011111111 mixed_0011111111

private theorem check_0011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111) (cross:=mixed_0011111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111) (ps:=profiles) box_0011111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw87,pw87,pw102] (by decide +kernel) (gx:=gap8Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_001111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half false false

private def pw103 := cornerPower qLo qHi (4618985/8388608:ℚ) (3883895269544,3883895269572) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (5866775/8388608:ℚ) (5673753088003,5673753088028) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (10910441/8388608:ℚ) (15167963714596,15167963714641) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw103,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (26924535/33554432:ℚ) (7054641065936,7054641065956) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (10147319/33554432:ℚ) (1502355567324,1502355567346) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (15018505/33554432:ℚ) (2796744796220,2796744796247) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (35313143/33554432:ℚ) (10843381586758,10843381586767) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw106,pw107,pw108,pw109]⟩

private def gap9Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(69009/524288:ℚ), (-66223/4194304:ℚ), (-7476841/8388608:ℚ)]

private def mixed_01000 : ℚ := (72459/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 2 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw19,pw17,pw111] (by decide +kernel) (gx:=gap9Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half false true

private def pw112 := cornerPower qLo qHi (348057/524288:ℚ) (5224012325567,5224012325592) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (438375/524288:ℚ) (7530263176804,7530263176822) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (610201/524288:ℚ) (12719023788482,12719023788505) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw112,pw112,pw113,pw114]⟩

private def pw115 := cornerPower qLo qHi (7774273/8388608:ℚ) (8864382941965,8864382941975) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (3579969/8388608:ℚ) (2593367191255,2593367191281) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (4808639/8388608:ℚ) (4139669950580,4139669950607) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw115,pw116,pw117,pw115]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw119 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_01001 : Fin 3 → ℚ := ![(-175551/2097152:ℚ), (156431/4194304:ℚ), (-3512627/4194304:ℚ)]

private def mixed_01001 : ℚ := (-372849/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 2 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw119,pw44,pw120] (by decide +kernel) (gx:=gap10Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 false check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def pw121 := cornerPower qLo qHi (25060169/33554432:ℚ) (6296233246050,6296233246073) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (8282953/33554432:ℚ) (1089012193149,1089012193168) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (12688567/33554432:ℚ) (2140973018194,2140973018219) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (37643081/33554432:ℚ) (11999013208248,11999013208265) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw42,pw3,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (29524359/33554432:ℚ) (8164405421321,8164405421335) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (4358535/33554432:ℚ) (393617513867,393617513879) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8224377/33554432:ℚ) (1076831103356,1076831103375) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (33718663/33554432:ℚ) (10077686415378,10077686415382) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw42,pw15,![pw125,pw126,pw127,pw128]⟩

private def gap11Cap : ℚ := 4*(pw64.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw64 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_0101000 : Fin 3 → ℚ := ![(423465/2097152:ℚ), (-358205/4194304:ℚ), (-7768823/8388608:ℚ)]

private def mixed_0101000 : ℚ := (88319/524288:ℚ)

private def form_0101000 : CornerBilinear := cornerBilinearOf 2 shift_0101000 mixed_0101000

private theorem check_0101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101000) (cross:=mixed_0101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101000) (ps:=profiles) box_0101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt8 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw43,pw129,pw130] (by decide +kernel) (gx:=gap11Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_0101001 : RayRectangle := box_010100.half false true

private def pw131 := cornerPower qLo qHi (7912093/8388608:ℚ) (9114740384939,9114740384947) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (1620637/8388608:ℚ) (738465475680,738465475695) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2573667/8388608:ℚ) (1537079149592,1537079149614) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw131,pw132,pw133,pw131]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw65.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101001 : Fin 3 → ℚ := ![(-71627/524288:ℚ), (-10239/4194304:ℚ), (-14827673/16777216:ℚ)]

private def mixed_0101001 : ℚ := (-259647/524288:ℚ)

private def form_0101001 : CornerBilinear := cornerBilinearOf 2 shift_0101001 mixed_0101001

private theorem check_0101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101001) (cross:=mixed_0101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101001) (ps:=profiles) box_0101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt21 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw46,pw18,pw89] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw134 := cornerPower qLo qHi (8024675/8388608:ℚ) (9321155272901,9321155272908) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (684643/8388608:ℚ) (188452988370,188452988378) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1412509/8388608:ℚ) (593904492885,593904492899) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw134,pw135,pw136,pw134]⟩

private def pw137 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01010100 : Fin 3 → ℚ := ![(59983/1048576:ℚ), (-369599/2097152:ℚ), (-15918639/16777216:ℚ)]

private def mixed_01010100 : ℚ := (-53795/131072:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 2 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt14 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw137,pw43,pw98] (by decide +kernel) (gx:=gap11Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw138 := cornerPower qLo qHi (15522613/16777216:ℚ) (8840961236288,8840961236298) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (842549/16777216:ℚ) (87284277552,87284277558) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2303179/16777216:ℚ) (429675603815,429675603827) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (16571189/16777216:ℚ) (9806064242164,9806064242168) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw64,pw42,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (32462043/33554432:ℚ) (9488939573332,9488939573339) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (1004763/33554432:ℚ) (38460455087,38460455092) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (3189541/33554432:ℚ) (239957277958,239957277967) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw142,pw143,pw144,pw142]⟩

private def gap13Cap : ℚ := 4*(pw86.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_0101010100 : Fin 3 → ℚ := ![(88041/524288:ℚ), (-340055/1048576:ℚ), (-8114575/8388608:ℚ)]

private def mixed_0101010100 : ℚ := (-14093/32768:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 2 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw87,pw137,pw145] (by decide +kernel) (gx:=gap13Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw146 := cornerPower qLo qHi (32483241/33554432:ℚ) (9498762448917,9498762448924) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (22615/33554432:ℚ) (94085769,94085772) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1071191/33554432:ℚ) (42567836402,42567836406) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33531817/33554432:ℚ) (9989319783295,9989319783298) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw86,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (32076189/33554432:ℚ) (9310796531805,9310796531813) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (618909/33554432:ℚ) (17843495069,17843495072) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2526819/33554432:ℚ) (165885544343,165885544350) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (33124765/33554432:ℚ) (9797805842820,9797805842824) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw86,pw64,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (32760307/33554432:ℚ) (9627495695340,9627495695345) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (254451/33554432:ℚ) (4361626998,4361627001) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1842701/33554432:ℚ) (100572594370,100572594376) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw154,pw155,pw156,pw154]⟩

private def pw157 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap14Cap : ℚ := 4*(pw157.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw157 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw97.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010100 : Fin 3 → ℚ := ![(214305/262144:ℚ), (-170609/262144:ℚ), (-16571531/16777216:ℚ)]

private def mixed_010101010100 : ℚ := (45347/4096:ℚ)

private def form_010101010100 : CornerBilinear := cornerBilinearOf 2 shift_010101010100 mixed_010101010100

private theorem check_010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010100) (cross:=mixed_010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010100) (ps:=profiles) box_010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw76,pw145] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def box_01010101010100 : RayRectangle := box_0101010101010.half true false

private def pw158 := cornerPower qLo qHi (32861691/33554432:ℚ) (9674761443701,9674761443706) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (168453/33554432:ℚ) (2268513985,2268513988) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (692741/33554432:ℚ) (21333125040,21333125044) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (33385979/33554432:ℚ) (9920547193121,9920547193125) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw157,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (16306335/16777216:ℚ) (9558819472937,9558819472943) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (53407/16777216:ℚ) (1101934360,1101934363) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (733025/16777216:ℚ) (69997612268,69997612273) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (16568479/16777216:ℚ) (9803522634145,9803522634150) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw157,pw86,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (16516707/16777216:ℚ) (9755014319889,9755014319894) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1635/16777216:ℚ) (4389296,4389299) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (522653/16777216:ℚ) (40949044479,40949044484) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw166,pw167,pw168,pw166]⟩

private def pw169 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap16Cap : ℚ := 4*(pw169.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw169 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw170.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010100 : Fin 3 → ℚ := ![(48127/262144:ℚ), (-58153/131072:ℚ), (-16462925/16777216:ℚ)]

private def mixed_01010101010100 : ℚ := (-21147/2048:ℚ)

private def form_01010101010100 : CornerBilinear := cornerBilinearOf 2 shift_01010101010100 mixed_01010101010100

private theorem check_01010101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010100) (cross:=mixed_01010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010100) (ps:=profiles) box_01010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt33 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw87,pw101] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01010101010101 : RayRectangle := box_0101010101010.half true true

private def box_010101010101010 : RayRectangle := box_01010101010101.half false false

private def pw171 := cornerPower qLo qHi (2060035/2097152:ℚ) (9720936914299,9720936914304) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (4349/2097152:ℚ) (558681672,558681675) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (53501/2097152:ℚ) (29835268567,29835268571) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2076419/2097152:ℚ) (9843760118949,9843760118953) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw169,pw157,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (8341697/8388608:ℚ) (9911510384585,9911510384588) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (46911/8388608:ℚ) (2691574201,2691574204) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (112447/8388608:ℚ) (10759054653,10759054657) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (8276161/8388608:ℚ) (9788374633047,9788374633051) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw169,pw7,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap18Cap : ℚ := 4*(pw179.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw179 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := 4*(pw169.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw169 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101010 : Fin 3 → ℚ := ![(749/32768:ℚ), (-114877/262144:ℚ), (-2057687/2097152:ℚ)]

private def mixed_010101010101010 : ℚ := (-29207/2048:ℚ)

private def form_010101010101010 : CornerBilinear := cornerBilinearOf 2 shift_010101010101010 mixed_010101010101010

private theorem check_010101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101010) (cross:=mixed_010101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101010) (ps:=profiles) box_010101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt19 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_010101010101011 : RayRectangle := box_01010101010101.half false true

private def pw180 := cornerPower qLo qHi (33461857/33554432:ℚ) (9956306976828,9956306976831) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (92575/33554432:ℚ) (878364831,878364834) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (616863/33554432:ℚ) (17750092797,17750092801) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (32937569/33554432:ℚ) (9710192029196,9710192029200) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw157,pw7,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw184.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101011 : Fin 3 → ℚ := ![(36003/131072:ℚ), (-121869/262144:ℚ), (-16494503/16777216:ℚ)]

private def mixed_010101010101011 : ℚ := (-22215/2048:ℚ)

private def form_010101010101011 : CornerBilinear := cornerBilinearOf 2 shift_010101010101011 mixed_010101010101011

private theorem check_010101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101011) (cross:=mixed_010101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101011) (ps:=profiles) box_010101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt35 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_01010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010101 :=
  adaptiveCornerCheck_split box_01010101010101 false check_010101010101010 check_010101010101011

private theorem check_0101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101010 :=
  adaptiveCornerCheck_split box_0101010101010 true check_01010101010100 check_01010101010101

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def box_01010101010110 : RayRectangle := box_0101010101011.half true false

private def pw185 := cornerPower qLo qHi (33132323/33554432:ℚ) (9801349330139,9801349330143) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (102179/33554432:ℚ) (1027114821,1027114824) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1470685/33554432:ℚ) (70348690905,70348690910) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (32608035/33554432:ℚ) (9556666351227,9556666351233) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw86,pw157,![pw185,pw186,pw187,pw188]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw170.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw170 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010110 : Fin 3 → ℚ := ![(211963/262144:ℚ), (-6479/8192:ℚ), (-16626761/16777216:ℚ)]

private def mixed_01010101010110 : ℚ := (6091/512:ℚ)

private def form_01010101010110 : CornerBilinear := cornerBilinearOf 2 shift_01010101010110 mixed_01010101010110

private theorem check_01010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010110) (cross:=mixed_01010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010110) (ps:=profiles) box_01010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt32 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw87,pw101] (by decide +kernel) (gx:=gap21Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01010101010111 : RayRectangle := box_0101010101011.half true true

private def box_010101010101110 : RayRectangle := box_01010101010111.half true false

private def pw189 := cornerPower qLo qHi (33268277/33554432:ℚ) (9865170619956,9865170619960) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (24011/33554432:ℚ) (103455743,103455747) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (810443/33554432:ℚ) (27357233851,27357233855) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (33006133/33554432:ℚ) (9742248497433,9742248497438) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw157,pw169,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (16666791/16777216:ℚ) (9895881263829,9895881263832) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (20647/16777216:ℚ) (244329754,244329757) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (634713/16777216:ℚ) (55713117793,55713117798) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (16273575/16777216:ℚ) (9528399736686,9528399736692) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw86,pw169,![pw193,pw194,pw195,pw196]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw184.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101110 : Fin 3 → ℚ := ![(230443/262144:ℚ), (-137395/131072:ℚ), (-16694223/16777216:ℚ)]

private def mixed_010101010101110 : ℚ := (8401/512:ℚ)

private def form_010101010101110 : CornerBilinear := cornerBilinearOf 2 shift_010101010101110 mixed_010101010101110

private theorem check_010101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101110) (cross:=mixed_010101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101110) (ps:=profiles) box_010101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt40 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw87,pw101] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_010101010101111 : RayRectangle := box_01010101010111.half true true

private def box_0101010101011110 : RayRectangle := box_010101010101111.half true false

private def pw197 := cornerPower qLo qHi (16684583/16777216:ℚ) (9912629990882,9912629990886) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (27097/16777216:ℚ) (375927220,375927223) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (354777/16777216:ℚ) (22159561731,22159561734) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16487975/16777216:ℚ) (9728131908633,9728131908638) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw157,pw179,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (33441031/33554432:ℚ) (9946487371688,9946487371691) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (17671/33554432:ℚ) (63638252,63638255) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1161977/33554432:ℚ) (48426076006,48426076011) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (32523527/33554432:ℚ) (9517440789574,9517440789580) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw86,pw179,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw206 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw206.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw206 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010101011110 : Fin 3 → ℚ := ![(183719/262144:ℚ), (-28793/65536:ℚ), (-8307207/8388608:ℚ)]

private def mixed_0101010101011110 : ℚ := (-205/32:ℚ)

private def form_0101010101011110 : CornerBilinear := cornerBilinearOf 2 shift_0101010101011110 mixed_0101010101011110

private theorem check_0101010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101011110) (cross:=mixed_0101010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101011110) (ps:=profiles) box_0101010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw87,pw101] (by decide +kernel) (gx:=gap21Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_0101010101011111 : RayRectangle := box_010101010101111.half true true

private theorem check_0101010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101011111 :=
  adaptiveCornerCheck_omitted (r:=box_0101010101011111) (main:=2) ![⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9661626868712,9661626868718),
    (9815995952123,9815995952130),
    (9931282074175,9931282074179)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010101111 :=
  adaptiveCornerCheck_split box_010101010101111 true check_0101010101011110 check_0101010101011111

private theorem check_01010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010111 :=
  adaptiveCornerCheck_split box_01010101010111 true check_010101010101110 check_010101010101111

private theorem check_0101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101011 :=
  adaptiveCornerCheck_split box_0101010101011 true check_01010101010110 check_01010101010111

private theorem check_010101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010101 :=
  adaptiveCornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def box_010101010110 : RayRectangle := box_01010101011.half true false

private def pw207 := cornerPower qLo qHi (33108285/33554432:ℚ) (9790081011276,9790081011280) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (602429/33554432:ℚ) (17096322182,17096322186) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (2543299/33554432:ℚ) (167603601160,167603601167) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32059709/33554432:ℚ) (9303215732482,9303215732490) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw64,pw86,![pw207,pw208,pw209,pw210]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw97.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110 : Fin 3 → ℚ := ![(107093/262144:ℚ), (-98853/262144:ℚ), (-16357107/16777216:ℚ)]

private def mixed_010101010110 : ℚ := (9469/4096:ℚ)

private def form_010101010110 : CornerBilinear := cornerBilinearOf 2 shift_010101010110 mixed_010101010110

private theorem check_010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110) (cross:=mixed_010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110) (ps:=profiles) box_010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt29 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw65,pw101] (by decide +kernel) (gx:=gap24Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_010101010111 : RayRectangle := box_01010101011.half true true

private def box_0101010101110 : RayRectangle := box_010101010111.half true false

private def pw211 := cornerPower qLo qHi (16722613/16777216:ℚ) (9948465055996,9948465055999) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (207541/16777216:ℚ) (9473275956,9473275960) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (1103179/16777216:ℚ) (133800328522,133800328529) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (15936181/16777216:ℚ) (9217196466939,9217196466947) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw64,pw157,![pw211,pw212,pw213,pw214]⟩

private def shift_0101010101110 : Fin 3 → ℚ := ![(61615/131072:ℚ), (-144947/262144:ℚ), (-16449295/16777216:ℚ)]

private def mixed_0101010101110 : ℚ := (35075/8192:ℚ)

private def form_0101010101110 : CornerBilinear := cornerBilinearOf 2 shift_0101010101110 mixed_0101010101110

private theorem check_0101010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010101110) (cross:=mixed_0101010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010101110) (ps:=profiles) box_0101010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt39 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw76,pw101] (by decide +kernel) (gx:=gap24Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_0101010101111 : RayRectangle := box_010101010111.half true true

private theorem check_0101010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101010101111) (main:=2) ![⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010111 :=
  adaptiveCornerCheck_split box_010101010111 true check_0101010101110 check_0101010101111

private theorem check_01010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_split box_01010101011 true check_010101010110 check_010101010111

private theorem check_0101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw215 := cornerPower qLo qHi (33283877/33554432:ℚ) (9872503548228,9872503548232) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1826597/33554432:ℚ) (99183074804,99183074811) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (4464859/33554432:ℚ) (408944668241,408944668252) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (31186725/33554432:ℚ) (8904913397109,8904913397119) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw42,pw64,![pw215,pw216,pw217,pw218]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw87.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110 : Fin 3 → ℚ := ![(229191/524288:ℚ), (-599881/1048576:ℚ), (-8255725/8388608:ℚ)]

private def mixed_0101010110 : ℚ := (28955/8192:ℚ)

private def form_0101010110 : CornerBilinear := cornerBilinearOf 2 shift_0101010110 mixed_0101010110

private theorem check_0101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110) (cross:=mixed_0101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110) (ps:=profiles) box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw76,pw67,pw101] (by decide +kernel) (gx:=gap25Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def box_01010101110 : RayRectangle := box_0101010111.half true false

private def box_010101011100 : RayRectangle := box_01010101110.half false false

private def box_0101010111000 : RayRectangle := box_010101011100.half true false

private def pw219 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (16390699/16777216:ℚ) (9637321390712,9637321390717) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (399915/16777216:ℚ) (26791597613,26791597618) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1435093/16777216:ℚ) (203008340560,203008340568) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (16128555/16777216:ℚ) (9394169900694,9394169900701) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw64,pw219,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (16433403/16777216:ℚ) (9677148346631,9677148346636) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (704763/16777216:ℚ) (65768645215,65768645220) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1916677/16777216:ℚ) (321139962191,321139962201) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15909115/16777216:ℚ) (9192397030036,9192397030044) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw224,pw64,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (33176617/33554432:ℚ) (9822125602246,9822125602250) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1195049/33554432:ℚ) (50628736503,50628736508) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (3523543/33554432:ℚ) (280986692783,280986692792) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (31603753/33554432:ℚ) (9094381565099,9094381565108) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw224,pw219,![pw229,pw230,pw231,pw232]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw87.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw233 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw233.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw233 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010111000 : Fin 3 → ℚ := ![(157701/524288:ℚ), (-76299/262144:ℚ), (-16229073/16777216:ℚ)]

private def mixed_0101010111000 : ℚ := (1193/1024:ℚ)

private def form_0101010111000 : CornerBilinear := cornerBilinearOf 2 shift_0101010111000 mixed_0101010111000

private theorem check_0101010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111000) (cross:=mixed_0101010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111000) (ps:=profiles) box_0101010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw87,pw65,pw88] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_0101010111001 : RayRectangle := box_010101011100.half true true

private theorem check_0101010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111001 :=
  adaptiveCornerCheck_omitted (r:=box_0101010111001) (main:=2) ![⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(58612799235,58612799240),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011100 :=
  adaptiveCornerCheck_split box_010101011100 true check_0101010111000 check_0101010111001

private def box_010101011101 : RayRectangle := box_01010101110.half false true

private theorem check_010101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_010101011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101110 :=
  adaptiveCornerCheck_split box_01010101110 false check_010101011100 check_010101011101

private def box_01010101111 : RayRectangle := box_0101010111.half true true

private theorem check_01010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_01010101111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_0101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_split box_0101010111 true check_01010101110 check_01010101111

private theorem check_010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def box_010101100 : RayRectangle := box_01010110.half false false

private def pw234 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (30729331/33554432:ℚ) (8698803615496,8698803615507) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (5563507/33554432:ℚ) (579553160887,579553160901) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (9116557/33554432:ℚ) (1267767293069,1267767293089) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (32826483/33554432:ℚ) (9658337608798,9658337608804) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw234,pw15,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (32982681/33554432:ℚ) (9731279342714,9731279342719) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (3622553/33554432:ℚ) (293603379050,293603379060) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (6863207/33554432:ℚ) (808365401399,808365401415) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (30885529/33554432:ℚ) (8768988826569,8768988826580) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw234,pw42,![pw239,pw240,pw241,pw242]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw65.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw243 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_010101100 : Fin 3 → ℚ := ![(242793/524288:ℚ), (-1119171/2097152:ℚ), (-16769845/16777216:ℚ)]

private def mixed_010101100 : ℚ := (320991/131072:ℚ)

private def form_010101100 : CornerBilinear := cornerBilinearOf 2 shift_010101100 mixed_010101100

private theorem check_010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101100) (cross:=mixed_010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101100) (ps:=profiles) box_010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw67,pw243,pw145] (by decide +kernel) (gx:=gap28Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_010101101 : RayRectangle := box_01010110.half false true

private def box_0101011010 : RayRectangle := box_010101101.half true false

private def pw244 := cornerPower qLo qHi (15923475/16777216:ℚ) (9205551422924,9205551422932) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (2291987/16777216:ℚ) (426370983336,426370983348) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (3999469/16777216:ℚ) (1030424122850,1030424122869) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw234,pw234,![pw244,pw245,pw246,pw244]⟩

private def pw247 := cornerPower qLo qHi (16378255/16777216:ℚ) (9625727174279,9625727174284) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (2746767/16777216:ℚ) (568042750935,568042750949) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (4593265/16777216:ℚ) (1283224499380,1283224499400) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (15329679/16777216:ℚ) (8667429862145,8667429862156) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw234,![pw247,pw248,pw249,pw250]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw67.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw67.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011010 : Fin 3 → ℚ := ![(167459/1048576:ℚ), (-48743/524288:ℚ), (-1972405/2097152:ℚ)]

private def mixed_0101011010 : ℚ := (9481/65536:ℚ)

private def form_0101011010 : CornerBilinear := cornerBilinearOf 2 shift_0101011010 mixed_0101011010

private theorem check_0101011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011010) (cross:=mixed_0101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011010) (ps:=profiles) box_0101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt26 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw45,pw46,pw101] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_0101011011 : RayRectangle := box_010101101.half true true

private def box_01010110110 : RayRectangle := box_0101011011.half true false

private def pw251 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (16206135/16777216:ℚ) (9465890164211,9465890164217) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (2050359/16777216:ℚ) (357358077650,357358077661) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3716809/16777216:ℚ) (917409740583,917409740601) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (15681847/16777216:ℚ) (8985135815146,8985135815155) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw234,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (33315975/33554432:ℚ) (9887597842689,9887597842693) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (5004423/33554432:ℚ) (489997110658,489997110671) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (8627065/33554432:ℚ) (1161586372764,1161586372784) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (30170247/33554432:ℚ) (8449298539559,8449298539572) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw251,![pw256,pw257,pw258,pw259]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw137.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010110110 : Fin 3 → ℚ := ![(87073/524288:ℚ), (-58597/524288:ℚ), (-3959591/4194304:ℚ)]

private def mixed_01010110110 : ℚ := (5855/32768:ℚ)

private def form_01010110110 : CornerBilinear := cornerBilinearOf 2 shift_01010110110 mixed_01010110110

private theorem check_01010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010110110) (cross:=mixed_01010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010110110) (ps:=profiles) box_01010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw67,pw243,pw88] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_01010110111 : RayRectangle := box_0101011011.half true true

private theorem check_01010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010110111 :=
  adaptiveCornerCheck_omitted (r:=box_01010110111) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011011 :=
  adaptiveCornerCheck_split box_0101011011 true check_01010110110 check_01010110111

private theorem check_010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101101 :=
  adaptiveCornerCheck_split box_010101101 true check_0101011010 check_0101011011

private theorem check_01010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010110 :=
  adaptiveCornerCheck_split box_01010110 false check_010101100 check_010101101

private def box_01010111 : RayRectangle := box_0101011.half true true

private def box_010101110 : RayRectangle := box_01010111.half true false

private def box_0101011100 : RayRectangle := box_010101110.half false false

private def box_01010111000 : RayRectangle := box_0101011100.half true false

private def box_010101110000 : RayRectangle := box_01010111000.half false false

private def pw260 := cornerPower qLo qHi (32686389/33554432:ℚ) (9593088618320,9593088618325) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2277685/33554432:ℚ) (140720602005,140720602012) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (5062347/33554432:ℚ) (499016610592,499016610605) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31637813/33554432:ℚ) (9109920992116,9109920992125) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw42,pw224,![pw260,pw261,pw262,pw263]⟩

private def pw264 := cornerPower qLo qHi (32538755/33554432:ℚ) (9524504678685,9524504678691) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (3178627/33554432:ℚ) (238657187394,238657187403) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (6258557/33554432:ℚ) (698434035753,698434035769) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (31490179/33554432:ℚ) (9042635720804,9042635720813) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw251,pw42,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (8280045/8388608:ℚ) (9795656445159,9795656445163) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (677869/8388608:ℚ) (185506242422,185506242430) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1419283/8388608:ℚ) (598425111906,598425111921) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (7755757/8388608:ℚ) (8830944029097,8830944029107) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw251,pw224,![pw268,pw269,pw270,pw271]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw65.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw76.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101110000 : Fin 3 → ℚ := ![(109289/524288:ℚ), (-88457/524288:ℚ), (-4003061/4194304:ℚ)]

private def mixed_010101110000 : ℚ := (783/2048:ℚ)

private def form_010101110000 : CornerBilinear := cornerBilinearOf 2 shift_010101110000 mixed_010101110000

private theorem check_010101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101110000) (cross:=mixed_010101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101110000) (ps:=profiles) box_010101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt56 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw65,pw67,pw88] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_010101110001 : RayRectangle := box_01010111000.half false true

private theorem check_010101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_010101110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111000 :=
  adaptiveCornerCheck_split box_01010111000 false check_010101110000 check_010101110001

private def box_01010111001 : RayRectangle := box_0101011100.half true true

private theorem check_01010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_01010111001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_0101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011100 :=
  adaptiveCornerCheck_split box_0101011100 true check_01010111000 check_01010111001

private def box_0101011101 : RayRectangle := box_010101110.half false true

private theorem check_0101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0101011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101110 :=
  adaptiveCornerCheck_split box_010101110 false check_0101011100 check_0101011101

private def box_010101111 : RayRectangle := box_01010111.half true true

private theorem check_010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_010101111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010111 :=
  adaptiveCornerCheck_split box_01010111 true check_010101110 check_010101111

private theorem check_0101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def box_01011000 : RayRectangle := box_0101100.half true false

private def pw272 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (29108377/33554432:ℚ) (7982836834802,7982836834817) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (8136857/33554432:ℚ) (1058725414597,1058725414616) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (12834663/33554432:ℚ) (2180175512944,2180175512969) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33302681/33554432:ℚ) (9881345219729,9881345219732) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw272,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (7240957/8388608:ℚ) (7920097245843,7920097245858) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (3046653/8388608:ℚ) (2008294719939,2008294719964) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (4293379/8388608:ℚ) (3458989089856,3458989089883) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (8289533/8388608:ℚ) (9813453167393,9813453167397) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw272,pw3,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (15669285/16777216:ℚ) (8973730601135,8973730601145) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5183525/16777216:ℚ) (1554243397391,1554243397414) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (7399387/16777216:ℚ) (2732168930006,2732168930033) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw272,pw272,![pw281,pw282,pw283,pw281]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw284 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw284.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw285 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_01011000 : Fin 3 → ℚ := ![(-705741/2097152:ℚ), (147555/1048576:ℚ), (-13276901/16777216:ℚ)]

private def mixed_01011000 : ℚ := (-47725/65536:ℚ)

private def form_01011000 : CornerBilinear := cornerBilinearOf 2 shift_01011000 mixed_01011000

private theorem check_01011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011000) (cross:=mixed_01011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011000) (ps:=profiles) box_01011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw284,pw285,pw102] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_01011001 : RayRectangle := box_0101100.half true true

private def box_010110010 : RayRectangle := box_01011001.half false false

private def pw286 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (30402181/33554432:ℚ) (8552479498511,8552479498523) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (9430661/33554432:ℚ) (1337692751169,1337692751190) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (13638011/33554432:ℚ) (2400388164161,2400388164187) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (32499333/33554432:ℚ) (9506221775219,9506221775225) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw286,pw272,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower qLo qHi (16285955/16777216:ℚ) (9539891144719,9539891144725) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3703043/16777216:ℚ) (912030153947,912030153965) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (5734141/16777216:ℚ) (1823932710578,1823932710602) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (15237379/16777216:ℚ) (8584861846302,8584861846314) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw286,pw15,![pw291,pw292,pw293,pw294]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw43.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010110010 : Fin 3 → ℚ := ![(432785/524288:ℚ), (-1923907/2097152:ℚ), (-9609561/8388608:ℚ)]

private def mixed_010110010 : ℚ := (185133/65536:ℚ)

private def form_010110010 : CornerBilinear := cornerBilinearOf 2 shift_010110010 mixed_010110010

private theorem check_010110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110010) (cross:=mixed_010110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110010) (ps:=profiles) box_010110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt26 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw243,pw32,pw101] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_010110011 : RayRectangle := box_01011001.half false true

private def box_0101100110 : RayRectangle := box_010110011.half true false

private def pw295 := cornerPower qLo qHi (31482285/33554432:ℚ) (9039043159601,9039043159610) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (8413613/33554432:ℚ) (1116365131496,1116365131515) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (12557907/33554432:ℚ) (2106135404541,2106135404566) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw286,pw286,![pw295,pw296,pw297,pw295]⟩

private def pw298 := cornerPower qLo qHi (16207249/16777216:ℚ) (9466921487731,9466921487737) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (4672913/16777216:ℚ) (1318670465298,1318670465319) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (6861423/16777216:ℚ) (2424097164618,2424097164644) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (15158673/16777216:ℚ) (8514685170553,8514685170565) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw272,pw286,![pw298,pw299,pw300,pw301]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw46.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw46.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw46 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101100110 : Fin 3 → ℚ := ![(137243/1048576:ℚ), (-6551/131072:ℚ), (-3887231/4194304:ℚ)]

private def mixed_0101100110 : ℚ := (261/4096:ℚ)

private def form_0101100110 : CornerBilinear := cornerBilinearOf 2 shift_0101100110 mixed_0101100110

private theorem check_0101100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100110) (cross:=mixed_0101100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100110) (ps:=profiles) box_0101100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt64 pt61 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw46,pw18,pw88] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0101100111 : RayRectangle := box_010110011.half true true

private def pw302 := cornerPower qLo qHi (33498999/33554432:ℚ) (9973828564871,9973828564874) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (8333175/33554432:ℚ) (1099496250620,1099496250640) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (12638345/33554432:ℚ) (2127557474400,2127557474426) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (29304695/33554432:ℚ) (8068338274161,8068338274176) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw272,pw15,![pw302,pw303,pw304,pw305]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101100111 : Fin 3 → ℚ := ![(141983/1048576:ℚ), (-66669/1048576:ℚ), (-15620229/16777216:ℚ)]

private def mixed_0101100111 : ℚ := (1281/16384:ℚ)

private def form_0101100111 : CornerBilinear := cornerBilinearOf 2 shift_0101100111 mixed_0101100111

private theorem check_0101100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101100111) (cross:=mixed_0101100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101100111) (ps:=profiles) box_0101100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt63 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw243,pw32,pw88] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_010110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110011 :=
  adaptiveCornerCheck_split box_010110011 true check_0101100110 check_0101100111

private theorem check_01011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011001 :=
  adaptiveCornerCheck_split box_01011001 false check_010110010 check_010110011

private theorem check_0101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_split box_0101100 true check_01011000 check_01011001

private def box_0101101 : RayRectangle := box_010110.half false true

private def box_01011010 : RayRectangle := box_0101101.half true false

private def pw306 := cornerPower qLo qHi (4151989/4194304:ℚ) (9840570662004,9840570662008) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (1530549/4194304:ℚ) (2023407432782,2023407432807) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2139467/4194304:ℚ) (3440561916322,3440561916350) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (3627701/4194304:ℚ) (7945153972654,7945153972670) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw3,pw272,![pw306,pw307,pw308,pw309]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw284.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011010 : Fin 3 → ℚ := ![(123447/262144:ℚ), (-261339/524288:ℚ), (-4589213/4194304:ℚ)]

private def mixed_01011010 : ℚ := (127961/131072:ℚ)

private def form_01011010 : CornerBilinear := cornerBilinearOf 2 shift_01011010 mixed_01011010

private theorem check_01011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011010) (cross:=mixed_01011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011010) (ps:=profiles) box_01011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt23 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw32,pw31,pw101] (by decide +kernel) (gx:=gap41Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_01011011 : RayRectangle := box_0101101.half true true

private def box_010110110 : RayRectangle := box_01011011.half true false

private def box_0101101100 : RayRectangle := box_010110110.half false false

private def pw310 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (32276565/33554432:ℚ) (9403151626220,9403151626227) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (11305045/33554432:ℚ) (1782956418187,1782956418210) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (15957931/33554432:ℚ) (3079047647048,3079047647076) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (30179413/33554432:ℚ) (8453367460218,8453367460230) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw310,pw272,![pw311,pw312,pw313,pw314]⟩

private def pw315 := cornerPower qLo qHi (33348859/33554432:ℚ) (9903070583067,9903070583070) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (10280187/33554432:ℚ) (1533653659760,1533653659783) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (14885637/33554432:ℚ) (2757630193962,2757630193989) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (29154555/33554432:ℚ) (8002918272068,8002918272083) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw310,pw286,![pw315,pw316,pw317,pw318]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw284.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw319 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0101101100 : Fin 3 → ℚ := ![(132385/1048576:ℚ), (-12289/262144:ℚ), (-484993/524288:ℚ)]

private def mixed_0101101100 : ℚ := (1817/32768:ℚ)

private def form_0101101100 : CornerBilinear := cornerBilinearOf 2 shift_0101101100 mixed_0101101100

private theorem check_0101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101100) (cross:=mixed_0101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101100) (ps:=profiles) box_0101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt65 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw319,pw16,pw118] (by decide +kernel) (gx:=gap42Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0101101101 : RayRectangle := box_010110110.half false true

private theorem check_0101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0101101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110110 :=
  adaptiveCornerCheck_split box_010110110 false check_0101101100 check_0101101101

private def box_010110111 : RayRectangle := box_01011011.half true true

private theorem check_010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_010110111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011011 :=
  adaptiveCornerCheck_split box_01011011 true check_010110110 check_010110111

private theorem check_0101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_split box_0101101 true check_01011010 check_01011011

private theorem check_010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half true false

private def box_01011100 : RayRectangle := box_0101110.half false false

private def box_010111000 : RayRectangle := box_01011100.half true false

private def box_0101110000 : RayRectangle := box_010111000.half false false

private def box_01011100000 : RayRectangle := box_0101110000.half true false

private def pw320 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (2012547/2097152:ℚ) (9368169174320,9368169174327) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (374147/2097152:ℚ) (650903578945,650903578960) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (608893/2097152:ℚ) (1408426507426,1408426507448) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (1947011/2097152:ℚ) (8889282869403,8889282869413) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw15,pw320,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (8280173/8388608:ℚ) (9795896456505,9795896456509) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (1726573/8388608:ℚ) (816423298119,816423298136) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (2729875/8388608:ℚ) (1687547738934,1687547738957) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (7493741/8388608:ℚ) (8362781526180,8362781526193) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw286,pw320,![pw325,pw326,pw327,pw328]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw45.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01011100000 : Fin 3 → ℚ := ![(76911/524288:ℚ), (-10621/131072:ℚ), (-3927795/4194304:ℚ)]

private def mixed_01011100000 : ℚ := (1799/16384:ℚ)

private def form_01011100000 : CornerBilinear := cornerBilinearOf 2 shift_01011100000 mixed_01011100000

private theorem check_01011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011100000) (cross:=mixed_01011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011100000) (ps:=profiles) box_01011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt70 pt63 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw43,pw319,pw88] (by decide +kernel) (gx:=gap36Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_01011100001 : RayRectangle := box_0101110000.half true true

private theorem check_01011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100001 :=
  adaptiveCornerCheck_omitted (r:=box_01011100001) (main:=2) ![⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110000 :=
  adaptiveCornerCheck_split box_0101110000 true check_01011100000 check_01011100001

private def box_0101110001 : RayRectangle := box_010111000.half false true

private theorem check_0101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0101110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111000 :=
  adaptiveCornerCheck_split box_010111000 false check_0101110000 check_0101110001

private def box_010111001 : RayRectangle := box_01011100.half true true

private theorem check_010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_010111001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011100 :=
  adaptiveCornerCheck_split box_01011100 true check_010111000 check_010111001

private def box_01011101 : RayRectangle := box_0101110.half false true

private theorem check_01011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_01011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_0101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_split box_0101110 false check_01011100 check_01011101

private def box_0101111 : RayRectangle := box_010111.half true true

private theorem check_0101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0101111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 true check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw329 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (6609695/8388608:ℚ) (6853981688578,6853981688598) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (4512543/8388608:ℚ) (3742996753804,3742996753832) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (5973217/8388608:ℚ) (5837772710667,5837772710691) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (8706847/8388608:ℚ) (10607925199049,10607925199056) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw329,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (13043149/16777216:ℚ) (6709717833988,6709717834009) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (16316979/16777216:ℚ) (9568710802132,9568710802138) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (17237453/16777216:ℚ) (10438266479991,10438266479997) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw329,pw0,![pw334,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (30727195/33554432:ℚ) (8697845279433,8697845279445) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (22338587/33554432:ℚ) (5247426092271,5247426092297) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (27993061/33554432:ℚ) (7503506135161,7503506135178) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw329,pw329,![pw337,pw338,pw339,pw337]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw340 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw340.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw340 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw341 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw342 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_011000 : Fin 3 → ℚ := ![(-763703/2097152:ℚ), (493351/2097152:ℚ), (-2676885/4194304:ℚ)]

private def mixed_011000 : ℚ := (-477765/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 2 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw341,pw101,pw342] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private def pw343 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (28826765/33554432:ℚ) (7860775780796,7860775780811) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (20438157/33554432:ℚ) (4557688497156,4557688497183) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (25699187/33554432:ℚ) (6552589926992,6552589927013) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (33021069/33554432:ℚ) (9749236858369,9749236858374) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw343,pw329,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (16493715/16777216:ℚ) (9733500214234,9733500214238) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (8105107/16777216:ℚ) (3156555546576,3156555546603) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (10769261/16777216:ℚ) (4952686520863,4952686520890) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (14396563/16777216:ℚ) (7846241843156,7846241843172) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw343,pw3,![pw348,pw349,pw350,pw351]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw352 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0110010 : Fin 3 → ℚ := ![(300527/524288:ℚ), (-613649/1048576:ℚ), (-5014081/4194304:ℚ)]

private def mixed_0110010 : ℚ := (497647/524288:ℚ)

private def form_0110010 : CornerBilinear := cornerBilinearOf 2 shift_0110010 mixed_0110010

private theorem check_0110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110010) (cross:=mixed_0110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110010) (ps:=profiles) box_0110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt23 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw352,pw341,pw102] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_0110011 : RayRectangle := box_011001.half false true

private def box_01100110 : RayRectangle := box_0110011.half true false

private def pw353 := cornerPower qLo qHi (7724409/8388608:ℚ) (8774437613095,8774437613106) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (4578681/8388608:ℚ) (3830318444960,3830318444987) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (5907079/8388608:ℚ) (5735655713853,5735655713877) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw343,pw343,![pw353,pw354,pw355,pw353]⟩

private def pw356 := cornerPower qLo qHi (8198705/8388608:ℚ) (9643576243602,9643576243608) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (5052977/8388608:ℚ) (4477981218451,4477981218478) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (6481359/8388608:ℚ) (6644257292746,6644257292767) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (7150129/8388608:ℚ) (7763214840484,7763214840500) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw329,pw343,![pw356,pw357,pw358,pw359]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw352.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw352.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01100110 : Fin 3 → ℚ := ![(108099/1048576:ℚ), (10051/2097152:ℚ), (-15070005/16777216:ℚ)]

private def mixed_01100110 : ℚ := (1623/131072:ℚ)

private def form_01100110 : CornerBilinear := cornerBilinearOf 2 shift_01100110 mixed_01100110

private theorem check_01100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100110) (cross:=mixed_01100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100110) (ps:=profiles) box_01100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw119,pw44,pw101] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_01100111 : RayRectangle := box_0110011.half true true

private def box_011001110 : RayRectangle := box_01100111.half true false

private def box_0110011100 : RayRectangle := box_011001110.half false false

private def pw360 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (31940073/33554432:ℚ) (9248251536376,9248251536384) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (17260009/33554432:ℚ) (3486641230130,3486641230158) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (22585879/33554432:ℚ) (5339794072382,5339794072408) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (29842921/33554432:ℚ) (8304468416409,8304468416422) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw343,pw360,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (31846117/33554432:ℚ) (9205169792814,9205169792822) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (19263205/33554432:ℚ) (4149446849494,4149446849521) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (24776987/33554432:ℚ) (6183839682572,6183839682595) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (29748965/33554432:ℚ) (8263067138406,8263067138420) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw365,pw343,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (4110925/4194304:ℚ) (9686760687747,9686760687752) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (2275917/4194304:ℚ) (3794782881452,3794782881480) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (2966963/4194304:ℚ) (5777027246462,5777027246487) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (3586637/4194304:ℚ) (7803081945505,7803081945521) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw365,pw360,![pw370,pw371,pw372,pw373]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw352.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw352 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw19.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110011100 : Fin 3 → ℚ := ![(111635/1048576:ℚ), (-5401/1048576:ℚ), (-3793845/4194304:ℚ)]

private def mixed_0110011100 : ℚ := (577/32768:ℚ)

private def form_0110011100 : CornerBilinear := cornerBilinearOf 2 shift_0110011100 mixed_0110011100

private theorem check_0110011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011100) (cross:=mixed_0110011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011100) (ps:=profiles) box_0110011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw31,pw340,pw118] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_0110011101 : RayRectangle := box_011001110.half false true

private theorem check_0110011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0110011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_011001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001110 :=
  adaptiveCornerCheck_split box_011001110 false check_0110011100 check_0110011101

private def box_011001111 : RayRectangle := box_01100111.half true true

private theorem check_011001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_011001111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100111 :=
  adaptiveCornerCheck_split box_01100111 true check_011001110 check_011001111

private theorem check_0110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_split box_0110011 true check_01100110 check_01100111

private theorem check_011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw374 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (14271549/16777216:ℚ) (7738527197201,7738527197218) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (17185731/16777216:ℚ) (10388668028186,10388668028192) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (16368701/16777216:ℚ) (9616829099753,9616829099758) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw374,pw0,![pw375,pw375,pw376,pw377]⟩

private def pw378 := cornerPower qLo qHi (32627959/33554432:ℚ) (9565923024169,9565923024175) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (24239351/33554432:ℚ) (5972518217177,5972518217200) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (30286601/33554432:ℚ) (8501003407925,8501003407937) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (28433655/33554432:ℚ) (7691551135111,7691551135128) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw374,pw329,![pw378,pw379,pw380,pw381]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw340.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw340 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw382 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def shift_0110100 : Fin 3 → ℚ := ![(116531/131072:ℚ), (-3782809/4194304:ℚ), (-13238367/8388608:ℚ)]

private def mixed_0110100 : ℚ := (139009/131072:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 2 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw382,pw145,pw145] (by decide +kernel) (gx:=gap52Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def pw383 := cornerPower qLo qHi (30578241/33554432:ℚ) (8631111870281,8631111870293) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (26383937/33554432:ℚ) (6831461185948,6831461185969) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (32336319/33554432:ℚ) (9430757858619,9430757858626) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw374,pw374,![pw383,pw384,pw385,pw383]⟩

private def pw386 := cornerPower qLo qHi (30445971/33554432:ℚ) (8572012281354,8572012281365) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (36662893/33554432:ℚ) (11507589151304,11507589151318) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw386,pw386,pw387,pw386]⟩

private def pw388 := cornerPower qLo qHi (32480663/33554432:ℚ) (9497567637138,9497567637144) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (28286359/33554432:ℚ) (7628494296649,7628494296666) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (34628201/33554432:ℚ) (10511927270167,10511927270174) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw374,![pw388,pw389,pw390,pw389]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw382.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap54Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw382.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010 : Fin 3 → ℚ := ![(197887/2097152:ℚ), (14713/524288:ℚ), (-14752171/16777216:ℚ)]

private def mixed_01101010 : ℚ := (451/262144:ℚ)

private def form_01101010 : CornerBilinear := cornerBilinearOf 2 shift_01101010 mixed_01101010

private theorem check_01101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010) (cross:=mixed_01101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010) (ps:=profiles) box_01101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw118,pw98,pw101] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half true false

private def box_0110101100 : RayRectangle := box_011010110.half false false

private def pw391 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (31601249/33554432:ℚ) (9093239534437,9093239534446) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (25309793/33554432:ℚ) (6395926057707,6395926057729) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (31313311/33554432:ℚ) (8962269493477,8962269493487) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (29504097/33554432:ℚ) (8155526541105,8155526541119) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw374,pw391,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (31529445/33554432:ℚ) (9060513513319,9060513513329) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (27335141/33554432:ℚ) (7225918351588,7225918351607) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (33482267/33554432:ℚ) (9965933904298,9965933904301) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (29432293/33554432:ℚ) (8124090492012,8124090492026) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw396,pw374,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower qLo qHi (32552157/33554432:ℚ) (9530723132090,9530723132097) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (26260701/33554432:ℚ) (6780955939977,6780955939998) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (32459555/33554432:ℚ) (9487786912690,9487786912697) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (28357853/33554432:ℚ) (7659076669962,7659076669979) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw396,pw391,![pw401,pw402,pw403,pw404]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw382.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw382 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw110.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw110 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101100 : Fin 3 → ℚ := ![(25379/262144:ℚ), (1339/65536:ℚ), (-14864297/16777216:ℚ)]

private def mixed_0110101100 : ℚ := (37/8192:ℚ)

private def form_0110101100 : CornerBilinear := cornerBilinearOf 2 shift_0110101100 mixed_0110101100

private theorem check_0110101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101100) (cross:=mixed_0110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101100) (ps:=profiles) box_0110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw44,pw101,pw118] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_0110101101 : RayRectangle := box_011010110.half false true

private theorem check_0110101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0110101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010110 :=
  adaptiveCornerCheck_split box_011010110 false check_0110101100 check_0110101101

private def box_011010111 : RayRectangle := box_01101011.half true true

private theorem check_011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_011010111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_split box_01101011 true check_011010110 check_011010111

private theorem check_0110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half true false

private def box_01101100 : RayRectangle := box_0110110.half false false

private def box_011011000 : RayRectangle := box_01101100.half true false

private def box_0110110000 : RayRectangle := box_011011000.half false false

private def pw405 := cornerPower qLo qHi (7939729/8388608:ℚ) (9165251892560,9165251892569) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (5318289/8388608:ℚ) (4856321658423,4856321658450) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (6740335/8388608:ℚ) (7069931721063,7069931721082) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (7415441/8388608:ℚ) (8224710791905,8224710791919) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw329,pw365,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (31677539/33554432:ℚ) (9128057823894,9128057823903) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (23288931/33554432:ℚ) (5605629791321,5605629791346) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (29139869/33554432:ℚ) (7996529748727,7996529748742) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (29580387/33554432:ℚ) (8188975645346,8188975645360) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw391,pw329,![pw409,pw410,pw411,pw412]⟩

private def pw413 := cornerPower qLo qHi (32708621/33554432:ℚ) (9603432306410,9603432306415) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (22222861/33554432:ℚ) (5204404988857,5204404988883) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (28108787/33554432:ℚ) (7552731426332,7552731426350) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (28514317/33554432:ℚ) (7726163340663,7726163340679) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw391,pw365,![pw413,pw414,pw415,pw416]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw340.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw340 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw119.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw119 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110110000 : Fin 3 → ℚ := ![(26475/262144:ℚ), (9187/1048576:ℚ), (-15018519/16777216:ℚ)]

private def mixed_0110110000 : ℚ := (639/65536:ℚ)

private def form_0110110000 : CornerBilinear := cornerBilinearOf 2 shift_0110110000 mixed_0110110000

private theorem check_0110110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110110000) (cross:=mixed_0110110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110110000) (ps:=profiles) box_0110110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw17,pw382,pw118] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_0110110001 : RayRectangle := box_011011000.half false true

private theorem check_0110110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0110110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_011011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011000 :=
  adaptiveCornerCheck_split box_011011000 false check_0110110000 check_0110110001

private def box_011011001 : RayRectangle := box_01101100.half true true

private theorem check_011011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_011011001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101100 :=
  adaptiveCornerCheck_split box_01101100 true check_011011000 check_011011001

private def box_01101101 : RayRectangle := box_0110110.half false true

private theorem check_01101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_01101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_0110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110110 :=
  adaptiveCornerCheck_split box_0110110 false check_01101100 check_01101101

private def box_0110111 : RayRectangle := box_011011.half true true

private theorem check_0110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0110111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half true false

private def box_011100 : RayRectangle := box_01110.half false false

private def box_0111000 : RayRectangle := box_011100.half true false

private def box_01110000 : RayRectangle := box_0111000.half false false

private def box_011100000 : RayRectangle := box_01110000.half true false

private def box_0111000000 : RayRectangle := box_011100000.half false false

private def pw417 := cornerPower qLo qHi (2009589/2097152:ℚ) (9346354984865,9346354984872) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (829941/2097152:ℚ) (2301026043734,2301026043760) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (1136139/2097152:ℚ) (3785170558171,3785170558199) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (1878517/2097152:ℚ) (8398763802893,8398763802906) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw3,pw310,![pw417,pw418,pw419,pw420]⟩

private def pw421 := cornerPower qLo qHi (16020991/16777216:ℚ) (9295063857600,9295063857607) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (7632383/16777216:ℚ) (2869776919879,2869776919907) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (10193409/16777216:ℚ) (4539556317849,4539556317876) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (14972415/16777216:ℚ) (8349460425122,8349460425136) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw360,pw3,![pw421,pw422,pw423,pw424]⟩

private def pw425 := cornerPower qLo qHi (33096309/33554432:ℚ) (9784468794629,9784468794633) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (14221941/33554432:ℚ) (2565312127747,2565312127773) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (19332491/33554432:ℚ) (4173126895982,4173126896009) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (28902005/33554432:ℚ) (7893319604073,7893319604088) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw360,pw310,![pw425,pw426,pw427,pw428]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw32.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0111000000 : Fin 3 → ℚ := ![(59863/524288:ℚ), (-5949/262144:ℚ), (-3834933/4194304:ℚ)]

private def mixed_0111000000 : ℚ := (2005/65536:ℚ)

private def form_0111000000 : CornerBilinear := cornerBilinearOf 2 shift_0111000000 mixed_0111000000

private theorem check_0111000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111000000) (cross:=mixed_0111000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111000000) (ps:=profiles) box_0111000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt93 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw18,pw352,pw118] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private def box_0111000001 : RayRectangle := box_011100000.half false true

private theorem check_0111000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0111000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100000 :=
  adaptiveCornerCheck_split box_011100000 false check_0111000000 check_0111000001

private def box_011100001 : RayRectangle := box_01110000.half true true

private theorem check_011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_011100001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110000 :=
  adaptiveCornerCheck_split box_01110000 true check_011100000 check_011100001

private def box_01110001 : RayRectangle := box_0111000.half false true

private theorem check_01110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_01110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_0111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111000 :=
  adaptiveCornerCheck_split box_0111000 false check_01110000 check_01110001

private def box_0111001 : RayRectangle := box_011100.half true true

private theorem check_0111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_0111001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011100 :=
  adaptiveCornerCheck_split box_011100 true check_0111000 check_0111001

private def box_011101 : RayRectangle := box_01110.half false true

private theorem check_011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_01110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_split box_01110 false check_011100 check_011101

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_01111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw429 := cornerPower qLo qHi (9126691/16777216:ℚ) (3810004906575,3810004906603) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (11844829/16777216:ℚ) (5759274455263,5759274455287) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (21709603/16777216:ℚ) (15045547634064,15045547634108) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw429,pw430,pw429,pw431]⟩

private def pw432 := cornerPower qLo qHi (6697389/8388608:ℚ) (6998668630766,6998668630786) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (3788371/8388608:ℚ) (2836688657487,2836688657514) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (2503085/8388608:ℚ) (1470804756005,1470804756027) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (8794541/8388608:ℚ) (10777762903505,10777762903513) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(-220673/8388608:ℚ), (597843/4194304:ℚ), (-14952053/16777216:ℚ)]

private def mixed_10000 : ℚ := (73107/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt96 pt6 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw110,pw17,pw19,pw436] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw437 := cornerPower qLo qHi (22008693/33554432:ℚ) (5125133473580,5125133473606) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (28322955/33554432:ℚ) (7644143011077,7644143011094) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (38785909/33554432:ℚ) (12581496793934,12581496793956) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw437,pw438,pw437,pw439]⟩

private def pw440 := cornerPower qLo qHi (30915197/33554432:ℚ) (8782343206160,8782343206171) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (19416451/33554432:ℚ) (4201888703087,4201888703114) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (14137981/33554432:ℚ) (2541350207793,2541350207819) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw440,pw441,pw442,pw440]⟩

private def pw443 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(55691/2097152:ℚ), (-301667/4194304:ℚ), (-14052543/16777216:ℚ)]

private def mixed_10001 : ℚ := (-185165/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw382,pw443,pw120] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw444 := cornerPower qLo qHi (12473855/16777216:ℚ) (6251509387101,6251509387124) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (6400513/16777216:ℚ) (2171126315071,2171126315096) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (4085247/16777216:ℚ) (1065670656645,1065670656664) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (18765311/16777216:ℚ) (11942246491961,11942246491979) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (14728805/16777216:ℚ) (8135169251205,8135169251220) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (4145563/16777216:ℚ) (1090715815532,1090715815551) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (2145893/16777216:ℚ) (384106128042,384106128053) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (16825957/16777216:ℚ) (10046085282279,10046085282283) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw15,pw42,![pw448,pw449,pw450,pw451]⟩

private def shift_1001000 : Fin 3 → ℚ := ![(-50547/524288:ℚ), (223495/1048576:ℚ), (-3885033/4194304:ℚ)]

private def mixed_1001000 : ℚ := (22195/131072:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt100 pt10 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw129,pw43,pw130] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw452 := cornerPower qLo qHi (31557493/33554432:ℚ) (9073291732856,9073291732865) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (10385547/33554432:ℚ) (1558640945981,1558640946004) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (6391669/33554432:ℚ) (722124457933,722124457949) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw452,pw453,pw454,pw452]⟩

private def shift_1001001 : Fin 3 → ℚ := ![(-57559/4194304:ℚ), (-8149/65536:ℚ), (-7416187/8388608:ℚ)]

private def mixed_1001001 : ℚ := (-258037/524288:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt97 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw18,pw46,pw89] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw455 := cornerPower qLo qHi (16027125/16777216:ℚ) (9300705095211,9300705095219) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (2847243/16777216:ℚ) (601327044710,601327044725) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (1347061/16777216:ℚ) (183627977315,183627977323) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw455,pw456,pw457,pw455]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(-393503/2097152:ℚ), (2285/32768:ℚ), (-7961381/8388608:ℚ)]

private def mixed_10010100 : ℚ := (-105985/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt101 pt12 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw43,pw137,pw98] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw458 := cornerPower qLo qHi (15324967/16777216:ℚ) (8663207626178,8663207626190) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (4597977/16777216:ℚ) (1285311562973,1285311562994) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (2742055/16777216:ℚ) (566499041838,566499041852) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (16373543/16777216:ℚ) (9621338294895,9621338294901) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw15,pw234,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (32926601/33554432:ℚ) (9705067660048,9705067660053) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (6919287/33554432:ℚ) (818859451394,818859451411) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (3566473/33554432:ℚ) (286432074580,286432074590) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (30829449/33554432:ℚ) (8743766176810,8743766176821) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw42,pw234,![pw462,pw463,pw464,pw465]⟩

private def shift_100101010 : Fin 3 → ℚ := ![(-569717/1048576:ℚ), (248099/524288:ℚ), (-8384459/8388608:ℚ)]

private def mixed_100101010 : ℚ := (319973/131072:ℚ)

private def form_100101010 : CornerBilinear := cornerBilinearOf 2 shift_100101010 mixed_100101010

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010) (cross:=mixed_100101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010) (ps:=profiles) box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw243,pw67,pw145] (by decide +kernel) (gx:=gap5Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw466 := cornerPower qLo qHi (7944793/8388608:ℚ) (9174518748590,9174518748598) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (2016679/8388608:ℚ) (1044296955737,1044296955756) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1129049/8388608:ℚ) (416422264886,416422264898) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw234,pw234,![pw466,pw467,pw468,pw466]⟩

private def pw469 := cornerPower qLo qHi (16338603/16777216:ℚ) (9588817324982,9588817324988) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (4632917/16777216:ℚ) (1300826380723,1300826380743) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (2707115/16777216:ℚ) (555100732249,555100732263) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (15290027/16777216:ℚ) (8631922978072,8631922978084) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw234,pw15,![pw469,pw470,pw471,pw472]⟩

private def shift_1001010110 : Fin 3 → ℚ := ![(-109237/1048576:ℚ), (179117/1048576:ℚ), (-15781293/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (9525/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt102 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw46,pw45,pw101] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw473 := cornerPower qLo qHi (32350331/33554432:ℚ) (9437235697901,9437235697908) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (7495557/33554432:ℚ) (929554870881,929554870898) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (4038779/33554432:ℚ) (348840816356,348840816367) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (31301755/33554432:ℚ) (8957027835853,8957027835863) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw251,pw234,![pw473,pw474,pw475,pw476]⟩

private def pw477 := cornerPower qLo qHi (8310621/8388608:ℚ) (9853050786875,9853050786879) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (2175139/8388608:ℚ) (1177308852289,1177308852309) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (1232733/8388608:ℚ) (478641265727,478641265740) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (7524189/8388608:ℚ) (8416700963223,8416700963236) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw251,pw15,![pw477,pw478,pw479,pw480]⟩

private def shift_10010101110 : Fin 3 → ℚ := ![(-32257/262144:ℚ), (46457/262144:ℚ), (-7920333/8388608:ℚ)]

private def mixed_10010101110 : ℚ := (5881/32768:ℚ)

private def form_10010101110 : CornerBilinear := cornerBilinearOf 2 shift_10010101110 mixed_10010101110

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101110) (cross:=mixed_10010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101110) (ps:=profiles) box_10010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw243,pw67,pw88] (by decide +kernel) (gx:=gap31Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10010101111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def box_100101100 : RayRectangle := box_10010110.half false false

private def box_1001011000 : RayRectangle := box_100101100.half true false

private def pw481 := cornerPower qLo qHi (31009971/33554432:ℚ) (8825053804227,8825053804238) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (4641613/33554432:ℚ) (434899478919,434899478931) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1649843/33554432:ℚ) (84407693429,84407693434) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (33107123/33554432:ℚ) (9789536420524,9789536420528) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw42,pw64,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (4055167/4194304:ℚ) (9479347842856,9479347842862) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (401281/4194304:ℚ) (242431080585,242431080594) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (123007/4194304:ℚ) (37211767837,37211767841) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw64,pw64,![pw485,pw486,pw487,pw485]⟩

private def shift_1001011000 : Fin 3 → ℚ := ![(-352773/1048576:ℚ), (23487/131072:ℚ), (-16234805/16777216:ℚ)]

private def mixed_1001011000 : ℚ := (-469/1024:ℚ)

private def form_1001011000 : CornerBilinear := cornerBilinearOf 2 shift_1001011000 mixed_1001011000

private theorem check_1001011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011000) (cross:=mixed_1001011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011000) (ps:=profiles) box_1001011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt110 pt18 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw137,pw87,pw145] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1001011001 : RayRectangle := box_100101100.half true true

private def pw488 := cornerPower qLo qHi (33251313/33554432:ℚ) (9857198813118,9857198813122) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (4497423/33554432:ℚ) (413682046381,413682046393) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (1794033/33554432:ℚ) (96395185893,96395185899) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (31154161/33554432:ℚ) (8890180641151,8890180641161) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw64,pw42,![pw488,pw489,pw490,pw491]⟩

private def shift_1001011001 : Fin 3 → ℚ := ![(-617091/1048576:ℚ), (472901/1048576:ℚ), (-8259905/8388608:ℚ)]

private def mixed_1001011001 : ℚ := (117151/32768:ℚ)

private def form_1001011001 : CornerBilinear := cornerBilinearOf 2 shift_1001011001 mixed_1001011001

private theorem check_1001011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011001) (cross:=mixed_1001011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011001) (ps:=profiles) box_1001011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt103 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw67,pw76,pw101] (by decide +kernel) (gx:=gap7Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_split box_100101100 true check_1001011000 check_1001011001

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def box_10010110100 : RayRectangle := box_1001011010.half false false

private def box_100101101000 : RayRectangle := box_10010110100.half true false

private def pw492 := cornerPower qLo qHi (32061507/33554432:ℚ) (9304042701651,9304042701659) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (2541501/33554432:ℚ) (167415840420,167415840428) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (604227/33554432:ℚ) (17177266113,17177266117) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (33110083/33554432:ℚ) (9790923696109,9790923696114) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw64,pw86,![pw492,pw493,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (16240689/16777216:ℚ) (9497899008779,9497899008785) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (536527/16777216:ℚ) (42685236190,42685236195) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (12239/16777216:ℚ) (106663026,106663029) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (16764977/16777216:ℚ) (9988440146034,9988440146037) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw86,pw7,![pw496,pw497,pw498,pw499]⟩

private def pw500 := cornerPower qLo qHi (8187987/8388608:ℚ) (9623602499291,9623602499297) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (462765/8388608:ℚ) (101296652722,101296652728) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (61523/8388608:ℚ) (4136718804,4136718807) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw500,pw501,pw502,pw500]⟩

private def shift_100101101000 : Fin 3 → ℚ := ![(-173209/262144:ℚ), (433983/524288:ℚ), (-4143717/4194304:ℚ)]

private def mixed_100101101000 : ℚ := (180265/16384:ℚ)

private def form_100101101000 : CornerBilinear := cornerBilinearOf 2 shift_100101101000 mixed_100101101000

private theorem check_100101101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101000) (cross:=mixed_100101101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101000) (ps:=profiles) box_100101101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw76,pw97,pw145] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_100101101001 : RayRectangle := box_10010110100.half true true

private def pw503 := cornerPower qLo qHi (33093723/33554432:ℚ) (9783257094158,9783257094163) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (2557861/33554432:ℚ) (169127134801,169127134809) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (587867/33554432:ℚ) (16445975261,16445975265) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (32045147/33554432:ℚ) (9296519109778,9296519109786) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw86,pw64,![pw503,pw504,pw505,pw506]⟩

private def shift_100101101001 : Fin 3 → ℚ := ![(-204207/524288:ℚ), (220567/524288:ℚ), (-4090363/4194304:ℚ)]

private def mixed_100101101001 : ℚ := (19027/8192:ℚ)

private def form_100101101001 : CornerBilinear := cornerBilinearOf 2 shift_100101101001 mixed_100101101001

private theorem check_100101101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101001) (cross:=mixed_100101101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101001) (ps:=profiles) box_100101101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt111 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw65,pw97,pw101] (by decide +kernel) (gx:=gap15Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_10010110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110100 :=
  adaptiveCornerCheck_split box_10010110100 true check_100101101000 check_100101101001

private def box_10010110101 : RayRectangle := box_1001011010.half false true

private def box_100101101010 : RayRectangle := box_10010110101.half true false

private def box_1001011010100 : RayRectangle := box_100101101010.half true false

private def box_10010110101000 : RayRectangle := box_1001011010100.half false false

private def pw507 := cornerPower qLo qHi (8151897/8388608:ℚ) (9556458713355,9556458713361) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (367783/8388608:ℚ) (70382583238,70382583244) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (25433/8388608:ℚ) (1020002236,1020002239) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (8282969/8388608:ℚ) (9801139745821,9801139745826) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw86,pw157,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (32860105/33554432:ℚ) (9674021384604,9674021384609) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (694327/33554432:ℚ) (21410588410,21410588414) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (170039/33554432:ℚ) (2302459127,2302459130) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (33384393/33554432:ℚ) (9919800249794,9919800249798) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw157,pw7,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (16516221/16777216:ℚ) (9754559377955,9754559377960) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (523139/16777216:ℚ) (41009412046,41009412051) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (1149/16777216:ℚ) (2509471,2509474) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw157,pw157,![pw515,pw516,pw517,pw515]⟩

private def shift_10010110101000 : Fin 3 → ℚ := ![(-116583/262144:ℚ), (1365/8192:ℚ), (-1028851/1048576:ℚ)]

private def mixed_10010110101000 : ℚ := (-46127/4096:ℚ)

private def form_10010110101000 : CornerBilinear := cornerBilinearOf 2 shift_10010110101000 mixed_10010110101000

private theorem check_10010110101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110101000) (cross:=mixed_10010110101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110101000) (ps:=profiles) box_10010110101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw87,pw97,pw101] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010110101001 : RayRectangle := box_1001011010100.half false true

private def box_100101101010010 : RayRectangle := box_10010110101001.half true false

private def pw518 := cornerPower qLo qHi (8239783/8388608:ℚ) (9720269408200,9720269408205) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (214361/8388608:ℚ) (29914192200,29914192204) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (17753/8388608:ℚ) (576962417,576962420) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (8305319/8388608:ℚ) (9843089512410,9843089512414) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw157,pw169,![pw518,pw519,pw520,pw521]⟩

private def pw522 := cornerPower qLo qHi (16682973/16777216:ℚ) (9911113966630,9911113966634) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (225315/16777216:ℚ) (10790994659,10790994663) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (94243/16777216:ℚ) (2710741989,2710741992) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (16551901/16777216:ℚ) (9787980039923,9787980039927) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw7,pw169,![pw522,pw523,pw524,pw525]⟩

private def shift_100101101010010 : Fin 3 → ℚ := ![(-116463/262144:ℚ), (1919/65536:ℚ), (-2057687/2097152:ℚ)]

private def mixed_100101101010010 : ℚ := (-28207/2048:ℚ)

private def form_100101101010010 : CornerBilinear := cornerBilinearOf 2 shift_100101101010010 mixed_100101101010010

private theorem check_100101101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101010010) (cross:=mixed_100101101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101010010) (ps:=profiles) box_100101101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt120 pt19 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101101010011 : RayRectangle := box_10010110101001.half true true

private def pw526 := cornerPower qLo qHi (33460379/33554432:ℚ) (9955609971569,9955609971573) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (618341/33554432:ℚ) (17817547071,17817547075) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (94053/33554432:ℚ) (900695075,900695078) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (32936091/33554432:ℚ) (9709501433286,9709501433291) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw7,pw157,![pw526,pw527,pw528,pw529]⟩

private def shift_100101101010011 : Fin 3 → ℚ := ![(-123547/262144:ℚ), (36639/131072:ℚ), (-16494297/16777216:ℚ)]

private def mixed_100101101010011 : ℚ := (-21123/2048:ℚ)

private def form_100101101010011 : CornerBilinear := cornerBilinearOf 2 shift_100101101010011 mixed_100101101010011

private theorem check_100101101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101010011) (cross:=mixed_100101101010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101010011) (ps:=profiles) box_100101101010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt119 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_10010110101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110101001 :=
  adaptiveCornerCheck_split box_10010110101001 true check_100101101010010 check_100101101010011

private theorem check_1001011010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010100 :=
  adaptiveCornerCheck_split box_1001011010100 false check_10010110101000 check_10010110101001

private def box_1001011010101 : RayRectangle := box_100101101010.half true true

private def box_10010110101010 : RayRectangle := box_1001011010101.half false false

private def pw530 := cornerPower qLo qHi (33127325/33554432:ℚ) (9799006018429,9799006018434) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (1475683/33554432:ℚ) (70727990920,70727990926) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (97181/33554432:ℚ) (948632637,948632640) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (32603037/33554432:ℚ) (9554344803756,9554344803762) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw157,pw86,![pw530,pw531,pw532,pw533]⟩

private def shift_10010110101010 : Fin 3 → ℚ := ![(-212187/262144:ℚ), (108369/131072:ℚ), (-8317337/8388608:ℚ)]

private def mixed_10010110101010 : ℚ := (49477/4096:ℚ)

private def form_10010110101010 : CornerBilinear := cornerBilinearOf 2 shift_10010110101010 mixed_10010110101010

private theorem check_10010110101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110101010) (cross:=mixed_10010110101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110101010) (ps:=profiles) box_10010110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt115 pt119 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw87,pw97,pw101] (by decide +kernel) (gx:=gap17Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_10010110101011 : RayRectangle := box_1001011010101.half false true

private def box_100101101010110 : RayRectangle := box_10010110101011.half false false

private def pw534 := cornerPower qLo qHi (33266739/33554432:ℚ) (9864447777344,9864447777348) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (811981/33554432:ℚ) (27439565338,27439565342) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (25549/33554432:ℚ) (114153963,114153966) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (33004595/33554432:ℚ) (9741528992185,9741528992190) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw169,pw157,![pw534,pw535,pw536,pw537]⟩

private def pw538 := cornerPower qLo qHi (16665213/16777216:ℚ) (9894396298034,9894396298038) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (636291/16777216:ℚ) (55932813533,55932813538) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (19069/16777216:ℚ) (215401700,215401703) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (16271997/16777216:ℚ) (9526935367196,9526935367202) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw169,pw86,![pw538,pw539,pw540,pw541]⟩

private def shift_100101101010110 : Fin 3 → ℚ := ![(-134421/131072:ℚ), (229653/262144:ℚ), (-16691329/16777216:ℚ)]

private def mixed_100101101010110 : ℚ := (7799/512:ℚ)

private def form_100101101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101101010110 mixed_100101101010110

private theorem check_100101101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101010110) (cross:=mixed_100101101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101010110) (ps:=profiles) box_100101101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw87,pw97,pw101] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_100101101010111 : RayRectangle := box_10010110101011.half false true

private def box_1001011010101110 : RayRectangle := box_100101101010111.half false false

private def pw542 := cornerPower qLo qHi (16683773/16777216:ℚ) (9911867259910,9911867259913) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (355587/16777216:ℚ) (22239803323,22239803327) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (27907/16777216:ℚ) (393893234,393893237) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (16487165/16777216:ℚ) (9727374448289,9727374448294) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw179,pw157,![pw542,pw543,pw544,pw545]⟩

private def pw546 := cornerPower qLo qHi (16719459/16777216:ℚ) (9945491277194,9945491277197) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (582045/16777216:ℚ) (48565722843,48565722847) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (7779/16777216:ℚ) (52006562,52006565) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (16260707/16777216:ℚ) (9516460774438,9516460774444) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw179,pw86,![pw546,pw547,pw548,pw549]⟩

private def shift_1001011010101110 : Fin 3 → ℚ := ![(-13793/32768:ℚ), (183087/262144:ℚ), (-1038255/1048576:ℚ)]

private def mixed_1001011010101110 : ℚ := (-7685/1024:ℚ)

private def form_1001011010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001011010101110 mixed_1001011010101110

private theorem check_1001011010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010101110) (cross:=mixed_1001011010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010101110) (ps:=profiles) box_1001011010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw87,pw97,pw101] (by decide +kernel) (gx:=gap23Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_1001011010101111 : RayRectangle := box_100101101010111.half false true

private theorem check_1001011010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010101111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1001011010101111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_100101101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101010111 :=
  adaptiveCornerCheck_split box_100101101010111 false check_1001011010101110 check_1001011010101111

private theorem check_10010110101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110101011 :=
  adaptiveCornerCheck_split box_10010110101011 false check_100101101010110 check_100101101010111

private theorem check_1001011010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010101 :=
  adaptiveCornerCheck_split box_1001011010101 false check_10010110101010 check_10010110101011

private theorem check_100101101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101010 :=
  adaptiveCornerCheck_split box_100101101010 true check_1001011010100 check_1001011010101

private def box_100101101011 : RayRectangle := box_10010110101.half true true

private def box_1001011010110 : RayRectangle := box_100101101011.half false false

private def pw550 := cornerPower qLo qHi (33433797/33554432:ℚ) (9943077326817,9943077326821) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (2217787/33554432:ℚ) (134900512808,134900512814) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (403653/33554432:ℚ) (9063196231,9063196235) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (31860933/33554432:ℚ) (9211958457628,9211958457636) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw157,pw64,![pw550,pw551,pw552,pw553]⟩

private def shift_1001011010110 : Fin 3 → ℚ := ![(-18567/32768:ℚ), (253119/524288:ℚ), (-16454317/16777216:ℚ)]

private def mixed_1001011010110 : ℚ := (35303/8192:ℚ)

private def form_1001011010110 : CornerBilinear := cornerBilinearOf 2 shift_1001011010110 mixed_1001011010110

private theorem check_1001011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010110) (cross:=mixed_1001011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010110) (ps:=profiles) box_1001011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt116 pt123 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw76,pw97,pw101] (by decide +kernel) (gx:=gap17Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1001011010111 : RayRectangle := box_100101101011.half false true

private theorem check_1001011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1001011010111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_100101101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101011 :=
  adaptiveCornerCheck_split box_100101101011 false check_1001011010110 check_1001011010111

private theorem check_10010110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110101 :=
  adaptiveCornerCheck_split box_10010110101 true check_100101101010 check_100101101011

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_split box_1001011010 false check_10010110100 check_10010110101

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half false false

private def box_100101101100 : RayRectangle := box_10010110110.half true false

private def pw554 := cornerPower qLo qHi (8210037/8388608:ℚ) (9664710837822,9664710837827) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (965003/8388608:ℚ) (324686818406,324686818416) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (345717/8388608:ℚ) (63808099496,63808099501) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (7947893/8388608:ℚ) (9180193292351,9180193292359) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw64,pw224,![pw554,pw555,pw556,pw557]⟩

private def pw558 := cornerPower qLo qHi (33470765/33554432:ℚ) (9960508253205,9960508253208) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (3229395/33554432:ℚ) (244726836791,244726836800) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (964909/33554432:ℚ) (36070743504,36070743509) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (31373613/33554432:ℚ) (8989640085899,8989640085908) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw86,pw224,![pw558,pw559,pw560,pw561]⟩

private def shift_100101101100 : Fin 3 → ℚ := ![(-171639/524288:ℚ), (21127/65536:ℚ), (-8129175/8388608:ℚ)]

private def mixed_100101101100 : ℚ := (10885/8192:ℚ)

private def form_100101101100 : CornerBilinear := cornerBilinearOf 2 shift_100101101100 mixed_100101101100

private theorem check_100101101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101101100) (cross:=mixed_100101101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101101100) (ps:=profiles) box_100101101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt129 pt116 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw65,pw87,pw88] (by decide +kernel) (gx:=gap15Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_100101101101 : RayRectangle := box_10010110110.half true true

private theorem check_100101101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_100101101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_split box_10010110110 true check_100101101100 check_100101101101

private def box_10010110111 : RayRectangle := box_1001011011.half false true

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10010110111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 false check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def box_10010111000 : RayRectangle := box_1001011100.half false false

private def box_100101110000 : RayRectangle := box_10010111000.half true false

private def pw562 := cornerPower qLo qHi (32488483/33554432:ℚ) (9501192101500,9501192101506) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (6308829/33554432:ℚ) (707346839184,707346839200) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (3128355/33554432:ℚ) (232702457675,232702457684) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (31439907/33554432:ℚ) (9019765930352,9019765930361) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw42,pw251,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (32647865/33554432:ℚ) (9575174636946,9575174636952) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (5100871/33554432:ℚ) (505048842140,505048842154) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (2239161/33554432:ℚ) (136966936669,136966936676) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (31599289/33554432:ℚ) (9092345649605,9092345649614) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw224,pw42,![pw566,pw567,pw568,pw569]⟩

private def pw570 := cornerPower qLo qHi (16537905/16777216:ℚ) (9774865269697,9774865269702) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (2860751/16777216:ℚ) (605854957585,605854957599) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (1333553/16777216:ℚ) (180718036035,180718036043) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (15489329/16777216:ℚ) (8810933912382,8810933912392) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw224,pw251,![pw570,pw571,pw572,pw573]⟩

private def shift_100101110000 : Fin 3 → ℚ := ![(-94479/524288:ℚ), (115207/524288:ℚ), (-8007585/8388608:ℚ)]

private def mixed_100101110000 : ℚ := (393/1024:ℚ)

private def form_100101110000 : CornerBilinear := cornerBilinearOf 2 shift_100101110000 mixed_100101110000

private theorem check_100101110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110000) (cross:=mixed_100101110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110000) (ps:=profiles) box_100101110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw45,pw76,pw88] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_100101110001 : RayRectangle := box_10010111000.half true true

private theorem check_100101110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_100101110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_split box_10010111000 true check_100101110000 check_100101110001

private def box_10010111001 : RayRectangle := box_1001011100.half false true

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10010111001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 false check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half true true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1001011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_100101111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def box_1001100 : RayRectangle := box_100110.half true false

private def box_10011000 : RayRectangle := box_1001100.half false false

private def pw574 := cornerPower qLo qHi (28790355/33554432:ℚ) (7845045058080,7845045058096) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (17346989/33554432:ℚ) (3514530930043,3514530930071) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (12013139/33554432:ℚ) (1963173603390,1963173603414) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (32984659/33554432:ℚ) (9732204332381,9732204332386) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw3,pw272,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (28995957/33554432:ℚ) (7934026620315,7934026620331) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (12947083/33554432:ℚ) (2210519972210,2210519972235) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (8024437/33554432:ℚ) (1035635234569,1035635234588) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (33190261/33554432:ℚ) (9828528643782,9828528643786) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw272,pw15,![pw578,pw579,pw580,pw581]⟩

private def pw582 := cornerPower qLo qHi (975061/1048576:ℚ) (8911805555973,8911805555983) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (466731/1048576:ℚ) (2772253598441,2772253598467) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (319701/1048576:ℚ) (1521905593790,1521905593812) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw272,pw272,![pw582,pw583,pw584,pw582]⟩

private def shift_10011000 : Fin 3 → ℚ := ![(301143/2097152:ℚ), (-724431/2097152:ℚ), (-6597389/8388608:ℚ)]

private def mixed_10011000 : ℚ := (-51299/65536:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw285,pw284,pw102] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half false true

private def box_100110010 : RayRectangle := box_10011001.half true false

private def pw585 := cornerPower qLo qHi (30276945/33554432:ℚ) (8496708089138,8496708089150) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (13763247/33554432:ℚ) (2435418315847,2435418315873) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (9305425/33554432:ℚ) (1309646863729,1309646863750) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (32374097/33554432:ℚ) (9448226628227,9448226628234) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw272,pw286,![pw585,pw586,pw587,pw588]⟩

private def pw589 := cornerPower qLo qHi (8117393/8388608:ℚ) (9492427983790,9492427983796) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (2892655/8388608:ℚ) (1849796788248,1849796788272) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (1825937/8388608:ℚ) (892136516194,892136516212) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (7593105/8388608:ℚ) (8539213821037,8539213821049) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw15,pw286,![pw589,pw590,pw591,pw592]⟩

private def shift_100110010 : Fin 3 → ℚ := ![(-485005/524288:ℚ), (874315/1048576:ℚ), (-19206305/16777216:ℚ)]

private def mixed_100110010 : ℚ := (368909/131072:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt137 pt102 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw32,pw243,pw101] (by decide +kernel) (gx:=gap37Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half true true

private def pw593 := cornerPower qLo qHi (33385223/33554432:ℚ) (9920191144406,9920191144410) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (12752121/33554432:ℚ) (2157994439481,2157994439506) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (8219399/33554432:ℚ) (1075798243095,1075798243115) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (29190919/33554432:ℚ) (8018744994395,8018744994410) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw272,![pw593,pw594,pw595,pw596]⟩

private def shift_100110011 : Fin 3 → ℚ := ![(-142255/2097152:ℚ), (151637/1048576:ℚ), (-15592915/16777216:ℚ)]

private def mixed_100110011 : ℚ := (2339/32768:ℚ)

private def form_100110011 : CornerBilinear := cornerBilinearOf 2 shift_100110011 mixed_100110011

private theorem check_100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110011) (cross:=mixed_100110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110011) (ps:=profiles) box_100110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt136 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw18,pw46,pw88] (by decide +kernel) (gx:=gap37Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_split box_10011001 true check_100110010 check_100110011

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 false check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half true true

private def box_10011010 : RayRectangle := box_1001101.half false false

private def pw597 := cornerPower qLo qHi (33056561/33554432:ℚ) (9765850523163,9765850523168) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (17275087/33554432:ℚ) (3491470037838,3491470037866) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (12085041/33554432:ℚ) (1981829715479,1981829715504) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (28862257/33554432:ℚ) (7876121077976,7876121077992) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw272,pw3,![pw597,pw598,pw599,pw600]⟩

private def shift_10011010 : Fin 3 → ℚ := ![(-140643/262144:ℚ), (526621/1048576:ℚ), (-18527797/16777216:ℚ)]

private def mixed_10011010 : ℚ := (270233/262144:ℚ)

private def form_10011010 : CornerBilinear := cornerBilinearOf 2 shift_10011010 mixed_10011010

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010) (cross:=mixed_10011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010) (ps:=profiles) box_10011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt99 pt136 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw31,pw32,pw101] (by decide +kernel) (gx:=gap35Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_10011011 : RayRectangle := box_1001101.half false true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw601 := cornerPower qLo qHi (502009/524288:ℚ) (9334909681983,9334909681990) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (251655/524288:ℚ) (3124427504705,3124427504733) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (174329/524288:ℚ) (1746105540762,1746105540786) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (469241/524288:ℚ) (8387761448018,8387761448030) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw272,pw310,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower qLo qHi (16144637/16777216:ℚ) (9409020658678,9409020658685) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (6924035/16777216:ℚ) (2459250659798,2459250659824) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (4610301/16777216:ℚ) (1290776089050,1290776089070) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (15096061/16777216:ℚ) (8459010366214,8459010366226) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw286,pw272,![pw605,pw606,pw607,pw608]⟩

private def pw609 := cornerPower qLo qHi (33212239/33554432:ℚ) (9838846015961,9838846015965) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (15022257/33554432:ℚ) (2797852285900,2797852285927) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (10143567/33554432:ℚ) (1501475215504,1501475215526) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (29017935/33554432:ℚ) (7943560279565,7943560279580) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw286,pw310,![pw609,pw610,pw611,pw612]⟩

private def shift_1001101100 : Fin 3 → ℚ := ![(-15175/262144:ℚ), (71953/524288:ℚ), (-1940081/2097152:ℚ)]

private def mixed_1001101100 : ℚ := (3659/65536:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw16,pw319,pw118] (by decide +kernel) (gx:=gap39Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1001101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_100110111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 false check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 true check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def box_100111000 : RayRectangle := box_10011100.half false false

private def box_1001110000 : RayRectangle := box_100111000.half true false

private def box_10011100000 : RayRectangle := box_1001110000.half false false

private def pw613 := cornerPower qLo qHi (32115653/33554432:ℚ) (9328959231014,9328959231021) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (9827387/33554432:ℚ) (1427975459122,1427975459144) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (5901253/33554432:ℚ) (636299142141,636299142155) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (31067077/33554432:ℚ) (8850825947041,8850825947052) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw320,pw15,![pw613,pw614,pw615,pw616]⟩

private def pw617 := cornerPower qLo qHi (33024115/33554432:ℚ) (9750662269351,9750662269356) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (11016077/33554432:ℚ) (1711265115464,1711265115488) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (6809715/33554432:ℚ) (798402261616,798402261632) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (29878387/33554432:ℚ) (8320116192235,8320116192248) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw320,pw286,![pw617,pw618,pw619,pw620]⟩

private def shift_10011100000 : Fin 3 → ℚ := ![(-12085/131072:ℚ), (165433/1048576:ℚ), (-15712985/16777216:ℚ)]

private def mixed_10011100000 : ℚ := (3617/32768:ℚ)

private def form_10011100000 : CornerBilinear := cornerBilinearOf 2 shift_10011100000 mixed_10011100000

private theorem check_10011100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011100000) (cross:=mixed_10011100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011100000) (ps:=profiles) box_10011100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt138 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw284,pw45,pw88] (by decide +kernel) (gx:=gap43Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_10011100001 : RayRectangle := box_1001110000.half false true

private theorem check_10011100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10011100001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_split box_1001110000 false check_10011100000 check_10011100001

private def box_1001110001 : RayRectangle := box_100111000.half true true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1001110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 true check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half false true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_100111001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 false check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half true true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1001111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def box_101000 : RayRectangle := box_10100.half false false

private def pw621 := cornerPower qLo qHi (25775041/33554432:ℚ) (6583270657226,6583270657248) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (32945215/33554432:ℚ) (9713764914264,9713764914269) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (34163649/33554432:ℚ) (10289291401831,10289291401835) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw0,pw329,![pw621,pw622,pw621,pw623]⟩

private def pw624 := cornerPower qLo qHi (6553727/8388608:ℚ) (6762224072161,6762224072182) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (6029185/8388608:ℚ) (5924705715410,5924705715434) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (4456575/8388608:ℚ) (3669684621560,3669684621587) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (8650879/8388608:ℚ) (10500052807320,10500052807326) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw329,pw3,![pw624,pw625,pw626,pw627]⟩

private def pw628 := cornerPower qLo qHi (15227891/16777216:ℚ) (8576390789388,8576390789400) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (14132237/16777216:ℚ) (7619141768571,7619141768588) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (11033587/16777216:ℚ) (5146734877471,5146734877497) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw329,pw329,![pw628,pw629,pw630,pw628]⟩

private def shift_101000 : Fin 3 → ℚ := ![(937141/4194304:ℚ), (-367537/1048576:ℚ), (-10727433/16777216:ℚ)]

private def mixed_101000 : ℚ := (-237263/524288:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt146 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw101,pw341,pw77] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half false true

private def box_1010010 : RayRectangle := box_101001.half true false

private def pw631 := cornerPower qLo qHi (7144469/8388608:ℚ) (7753477001768,7753477001784) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (6487019/8388608:ℚ) (6653455997616,6653455997637) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (5047317/8388608:ℚ) (4470033764117,4470033764144) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (8193045/8388608:ℚ) (9633026532352,9633026532357) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw329,pw343,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower qLo qHi (16391453/16777216:ℚ) (9638024066594,9638024066600) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (10871523/16777216:ℚ) (5027433068923,5027433068949) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (8002845/16777216:ℚ) (3093665846217,3093665846244) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (14294301/16777216:ℚ) (7758089869581,7758089869597) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw3,pw343,![pw635,pw636,pw637,pw638]⟩

private def shift_1010010 : Fin 3 → ℚ := ![(-2487021/4194304:ℚ), (1219961/2097152:ℚ), (-20029795/16777216:ℚ)]

private def mixed_1010010 : ℚ := (495259/524288:ℚ)

private def form_1010010 : CornerBilinear := cornerBilinearOf 2 shift_1010010 mixed_1010010

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010) (cross:=mixed_1010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010) (ps:=profiles) box_1010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt149 pt99 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw341,pw352,pw102] (by decide +kernel) (gx:=gap47Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_1010011 : RayRectangle := box_101001.half true true

private def box_10100110 : RayRectangle := box_1010011.half false false

private def pw639 := cornerPower qLo qHi (7667707/8388608:ℚ) (8672569792145,8672569792156) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (5963781/8388608:ℚ) (5823162884030,5823162884054) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (4521979/8388608:ℚ) (3755409574319,3755409574347) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw343,pw343,![pw639,pw640,pw641,pw639]⟩

private def pw642 := cornerPower qLo qHi (32545451/33554432:ℚ) (9527611398175,9527611398181) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (26174805/33554432:ℚ) (6745835441364,6745835441384) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (19962539/33554432:ℚ) (4390731566271,4390731566298) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (28351147/33554432:ℚ) (7656206183053,7656206183070) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw343,pw329,![pw642,pw643,pw644,pw645]⟩

private def shift_10100110 : Fin 3 → ℚ := ![(-12215/2097152:ℚ), (7467/65536:ℚ), (-3766833/4194304:ℚ)]

private def mixed_10100110 : ℚ := (3283/262144:ℚ)

private def form_10100110 : CornerBilinear := cornerBilinearOf 2 shift_10100110 mixed_10100110

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100110) (cross:=mixed_10100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100110) (ps:=profiles) box_10100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt148 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw44,pw119,pw101] (by decide +kernel) (gx:=gap49Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_10100111 : RayRectangle := box_1010011.half false true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def pw646 := cornerPower qLo qHi (31608027/33554432:ℚ) (9096330984121,9096330984130) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (25015077/33554432:ℚ) (6278286462426,6278286462449) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (19025115/33554432:ℚ) (4068454075759,4068454075787) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (29510875/33554432:ℚ) (8158496287839,8158496287853) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw343,pw365,![pw646,pw647,pw648,pw649]⟩

private def pw650 := cornerPower qLo qHi (31724383/33554432:ℚ) (9149461465571,9149461465579) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (22801569/33554432:ℚ) (5420842812948,5420842812973) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (17044319/33554432:ℚ) (3417835877334,3417835877362) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (29627231/33554432:ℚ) (8209539274204,8209539274218) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw360,pw343,![pw650,pw651,pw652,pw653]⟩

private def pw654 := cornerPower qLo qHi (32660415/33554432:ℚ) (9581009134444,9581009134449) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (23962689/33554432:ℚ) (5864834395971,5864834395995) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (17980351/33554432:ℚ) (3720074818912,3720074818939) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (28466111/33554432:ℚ) (7705471165181,7705471165197) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw360,pw365,![pw654,pw655,pw656,pw657]⟩

private def shift_1010011100 : Fin 3 → ℚ := ![(-16649/1048576:ℚ), (123047/1048576:ℚ), (-948367/1048576:ℚ)]

private def mixed_1010011100 : ℚ := (1167/65536:ℚ)

private def form_1010011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011100 mixed_1010011100

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011100) (cross:=mixed_1010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011100) (ps:=profiles) box_1010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt151 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw340,pw31,pw118] (by decide +kernel) (gx:=gap51Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1010011101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_101001111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 false check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 true check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 false check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half true true

private def box_101010 : RayRectangle := box_10101.half false false

private def box_1010100 : RayRectangle := box_101010.half true false

private def pw658 := cornerPower qLo qHi (28205749/33554432:ℚ) (7594066644394,7594066644411) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (34708811/33554432:ℚ) (10550738359087,10550738359094) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (32400053/33554432:ℚ) (9460235749014,9460235749021) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw0,pw374,![pw658,pw659,pw658,pw660]⟩

private def pw661 := cornerPower qLo qHi (16167013/16777216:ℚ) (9429697946026,9429697946033) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (15290267/16777216:ℚ) (8632137727261,8632137727272) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (11972709/16777216:ℚ) (5858136088054,5858136088078) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (14069861/16777216:ℚ) (7565910072557,7565910072574) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw329,pw374,![pw661,pw662,pw663,pw664]⟩

private def shift_1010100 : Fin 3 → ℚ := ![(-3801221/4194304:ℚ), (469075/524288:ℚ), (-26395677/16777216:ℚ)]

private def mixed_1010100 : ℚ := (34529/32768:ℚ)

private def form_1010100 : CornerBilinear := cornerBilinearOf 2 shift_1010100 mixed_1010100

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100) (cross:=mixed_1010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100) (ps:=profiles) box_1010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt156 pt148 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw102,pw44,pw145] (by decide +kernel) (gx:=gap45Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1010101 : RayRectangle := box_101010.half true true

private def box_10101010 : RayRectangle := box_1010101.half false false

private def pw665 := cornerPower qLo qHi (7521533/8388608:ℚ) (8411992443211,8411992443223) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (9255683/8388608:ℚ) (11687115449852,11687115449867) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw665,pw666,pw665,pw665]⟩

private def pw667 := cornerPower qLo qHi (30262493/33554432:ℚ) (8490280842722,8490280842734) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (32652067/33554432:ℚ) (9577128001512,9577128001518) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (26068189/33554432:ℚ) (6702336802300,6702336802321) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw374,pw374,![pw667,pw668,pw669,pw667]⟩

private def pw670 := cornerPower qLo qHi (32142419/33554432:ℚ) (9341285304214,9341285304222) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (34966445/33554432:ℚ) (10675134284719,10675134284727) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (27948115/33554432:ℚ) (7484419918587,7484419918605) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw374,pw0,![pw670,pw671,pw672,pw672]⟩

private def shift_10101010 : Fin 3 → ℚ := ![(37209/2097152:ℚ), (220425/2097152:ℚ), (-3686349/4194304:ℚ)]

private def mixed_10101010 : ℚ := (457/262144:ℚ)

private def form_10101010 : CornerBilinear := cornerBilinearOf 2 shift_10101010 mixed_10101010

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010) (cross:=mixed_10101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010) (ps:=profiles) box_10101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt158 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw88,pw89,pw66,pw88] (by decide +kernel) (gx:=gap54Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_10101011 : RayRectangle := box_1010101.half false true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def pw673 := cornerPower qLo qHi (31296383/33554432:ℚ) (8954591548949,8954591548958) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (31618177/33554432:ℚ) (9100961130132,9100961130140) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (25004927/33554432:ℚ) (6274249332085,6274249332107) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (29199231/33554432:ℚ) (8022364250597,8022364250612) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw391,pw374,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (2073483/2097152:ℚ) (9821708453701,9821708453705) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (2120821/2097152:ℚ) (10179472545830,10179472545835) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (1680267/2097152:ℚ) (7037927781594,7037927781614) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw391,pw0,![pw677,pw678,pw679,pw679]⟩

private def shift_101010110 : Fin 3 → ℚ := ![(10619/1048576:ℚ), (14085/131072:ℚ), (-14857193/16777216:ℚ)]

private def mixed_101010110 : ℚ := (581/131072:ℚ)

private def form_101010110 : CornerBilinear := cornerBilinearOf 2 shift_101010110 mixed_101010110

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010110) (cross:=mixed_101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010110) (ps:=profiles) box_101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt160 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw102,pw44,pw66] (by decide +kernel) (gx:=gap56Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_101010111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 false check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 true check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half false true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def pw680 := cornerPower qLo qHi (7874625/8388608:ℚ) (9046423180170,9046423180179) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (6805439/8388608:ℚ) (7178470252442,7178470252461) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (5253185/8388608:ℚ) (4762435455661,4762435455688) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (7350337/8388608:ℚ) (8110556480515,8110556480530) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw365,pw329,![pw680,pw681,pw682,pw683]⟩

private def pw684 := cornerPower qLo qHi (33375495/33554432:ℚ) (9915610028326,9915610028330) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (29539065/33554432:ℚ) (8170851875483,8170851875497) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (22889735/33554432:ℚ) (5454102091689,5454102091714) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (27084039/33554432:ℚ) (7120995280658,7120995280677) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw365,pw374,![pw684,pw685,pw686,pw687]⟩

private def shift_101011000 : Fin 3 → ℚ := ![(-409/262144:ℚ), (29237/262144:ℚ), (-7505823/8388608:ℚ)]

private def mixed_101011000 : ℚ := (1249/131072:ℚ)

private def form_101011000 : CornerBilinear := cornerBilinearOf 2 shift_101011000 mixed_101011000

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000) (cross:=mixed_101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000) (ps:=profiles) box_101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt157 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw118,pw17,pw118] (by decide +kernel) (gx:=gap58Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_101011001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1010111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 false check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def box_1011000 : RayRectangle := box_101100.half false false

private def box_10110000 : RayRectangle := box_1011000.half true false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def pw688 := cornerPower qLo qHi (15924385/16777216:ℚ) (9206385256926,9206385256934) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (10290015/16777216:ℚ) (4607934515769,4607934515796) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (7535777/16777216:ℚ) (2812418460998,2812418461025) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (14875809/16777216:ℚ) (8264235122665,8264235122679) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw3,pw360,![pw688,pw689,pw690,pw691]⟩

private def pw692 := cornerPower qLo qHi (3997847/4194304:ℚ) (9267856717934,9267856717942) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (2293609/4194304:ℚ) (3841643895244,3841643895272) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (1638551/4194304:ℚ) (2254334722584,2254334722610) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (3735703/4194304:ℚ) (8323310528060,8323310528073) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw310,pw3,![pw692,pw693,pw694,pw695]⟩

private def pw696 := cornerPower qLo qHi (32914327/33554432:ℚ) (9699334297281,9699334297286) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (19514473/33554432:ℚ) (4235559825075,4235559825102) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (14039959/33554432:ℚ) (2513480189713,2513480189739) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (28720023/33554432:ℚ) (7814691482265,7814691482280) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw310,pw360,![pw696,pw697,pw698,pw699]⟩

private def shift_1011000000 : Fin 3 → ℚ := ![(-35179/1048576:ℚ), (131179/1048576:ℚ), (-15339437/16777216:ℚ)]

private def mixed_1011000000 : ℚ := (1011/32768:ℚ)

private def form_1011000000 : CornerBilinear := cornerBilinearOf 2 shift_1011000000 mixed_1011000000

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011000000) (cross:=mixed_1011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011000000) (ps:=profiles) box_1011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt165 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw352,pw18,pw118] (by decide +kernel) (gx:=gap60Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_1011000001 : RayRectangle := box_101100000.half true true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1011000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_101100001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half true true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 true check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half false true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1011001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 false check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half true true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_101101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_10111) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def box_11000000000000000 : RayRectangle := box_1100000000000000.half true false

private def pw700 := cornerPower qLo qHi (33309677/33554432:ℚ) (9884635495881,9884635495885) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (375827/33554432:ℚ) (8093111390,8093111394) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (244755/33554432:ℚ) (4101154220,4101154224) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (33178605/33554432:ℚ) (9823058462022,9823058462026) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw7,pw179,![pw700,pw701,pw702,pw703]⟩

private def pw704 := cornerPower qLo qHi (33439995/33554432:ℚ) (9945998983796,9945998983799) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (245509/33554432:ℚ) (4121196902,4121196905) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (376581/33554432:ℚ) (8118861114,8118861117) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (33046779/33554432:ℚ) (9761270565526,9761270565531) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw169,pw179,![pw704,pw705,pw706,pw707]⟩

private def gap61Cap : ℚ := 4*(pw205.cert.values.hi)

private theorem gap61 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_uniform pw205 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000000000000000 : Fin 3 → ℚ := ![(749/32768:ℚ), (-5429/65536:ℚ), (-2057687/2097152:ℚ)]

private def mixed_11000000000000000 : ℚ := (-1121/256:ℚ)

private def form_11000000000000000 : CornerBilinear := cornerBilinearOf 2 shift_11000000000000000 mixed_11000000000000000

private theorem check_11000000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000000) (cross:=mixed_11000000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000000) (ps:=profiles) box_11000000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt168 pt37 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap18Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_11000000000000001 : RayRectangle := box_1100000000000000.half true true

private def box_110000000000000010 : RayRectangle := box_11000000000000001.half false false

private def pw708 := cornerPower qLo qHi (8344373/8388608:ℚ) (9916550393159,9916550393162) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (77003/8388608:ℚ) (5903947933,5903947936) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (8278837/8388608:ℚ) (9793391444976,9793391444981) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw179,pw179,![pw708,pw709,pw709,pw710]⟩

private def pw711 := cornerPower qLo qHi (16719781/16777216:ℚ) (9945794862907,9945794862911) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (188507/16777216:ℚ) (8133662064,8133662068) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (122971/16777216:ℚ) (4132723118,4132723121) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (16523173/16777216:ℚ) (9761067852135,9761067852140) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw179,pw169,![pw711,pw712,pw713,pw714]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw206.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw206 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000010 : Fin 3 → ℚ := ![(1761/32768:ℚ), (9267/65536:ℚ), (-514881/524288:ℚ)]

private def mixed_110000000000000010 : ℚ := (-5801/256:ℚ)

private def form_110000000000000010 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000010 mixed_110000000000000010

private theorem check_110000000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000010) (cross:=mixed_110000000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000010) (ps:=profiles) box_110000000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt121 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_110000000000000011 : RayRectangle := box_11000000000000001.half false true

private def pw715 := cornerPower qLo qHi (33507365/33554432:ℚ) (9977776760299,9977776760302) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (309211/33554432:ℚ) (5940415516,5940415519) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (32983077/33554432:ℚ) (9731464525105,9731464525110) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw169,pw169,![pw715,pw716,pw716,pw717]⟩

private def shift_110000000000000011 : Fin 3 → ℚ := ![(8333/65536:ℚ), (4383/32768:ℚ), (-16481003/16777216:ℚ)]

private def mixed_110000000000000011 : ℚ := (-1325/64:ℚ)

private def form_110000000000000011 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000011 mixed_110000000000000011

private theorem check_110000000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000011) (cross:=mixed_110000000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000011) (ps:=profiles) box_110000000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt170 pt171 pt169 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap62Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_11000000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000001 :=
  adaptiveCornerCheck_split box_11000000000000001 false check_110000000000000010 check_110000000000000011

private theorem check_1100000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_split box_1100000000000000 true check_11000000000000000 check_11000000000000001

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def box_11000000000000010 : RayRectangle := box_1100000000000001.half false false

private def box_110000000000000100 : RayRectangle := box_11000000000000010.half false false

private def pw718 := cornerPower qLo qHi (33403491/33554432:ℚ) (9928796032921,9928796032924) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (413085/33554432:ℚ) (9401140068,9401140071) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (216477/33554432:ℚ) (3375951497,3375951501) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (33075811/33554432:ℚ) (9774865738100,9774865738105) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw205,pw169,![pw718,pw719,pw720,pw721]⟩

private def pw722 := cornerPower qLo qHi (33504143/33554432:ℚ) (9976256122368,9976256122371) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (574577/33554432:ℚ) (15860600161,15860600165) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (115825/33554432:ℚ) (1252868246,1252868249) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (32914319/33554432:ℚ) (9699330560773,9699330560778) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw205,pw157,![pw722,pw723,pw724,pw725]⟩

private def pw726 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap63Cap : ℚ := 4*(pw726.cert.values.hi)

private theorem gap63 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_uniform pw726 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000000000100 : Fin 3 → ℚ := ![(721/16384:ℚ), (36639/131072:ℚ), (-16494297/16777216:ℚ)]

private def mixed_110000000000000100 : ℚ := (-6219/256:ℚ)

private def form_110000000000000100 : CornerBilinear := cornerBilinearOf 2 shift_110000000000000100 mixed_110000000000000100

private theorem check_110000000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000100) (cross:=mixed_110000000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000100) (ps:=profiles) box_110000000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap63Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_110000000000000101 : RayRectangle := box_11000000000000010.half false true

private def box_1100000000000001010 : RayRectangle := box_110000000000000101.half true false

private def pw727 := cornerPower qLo qHi (3/256:ℚ) (8694593040,8694593044) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (16728421/16777216:ℚ) (9953942042254,9953942042257) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (245403/16777216:ℚ) (12355131161,12355131164) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (81563/16777216:ℚ) (2155869246,2155869249) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (16499045/16777216:ℚ) (9738486048080,9738486048085) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw205,pw727,![pw728,pw729,pw730,pw731]⟩

private def pw732 := cornerPower qLo qHi (33495865/33554432:ℚ) (9972349673861,9972349673864) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (451783/33554432:ℚ) (10834788642,10834788646) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (189639/33554432:ℚ) (2737070910,2737070913) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (32971577/33554432:ℚ) (9726087283201,9726087283206) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw179,pw727,![pw732,pw733,pw734,pw735]⟩

private def pw736 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw736.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw736 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (3/256:ℚ) pw184.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((3/256:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw184 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000000001010 : Fin 3 → ℚ := ![(2601/32768:ℚ), (15137/65536:ℚ), (-8244703/8388608:ℚ)]

private def mixed_1100000000000001010 : ℚ := (-369/16:ℚ)

private def form_1100000000000001010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000001010 mixed_1100000000000001010

private theorem check_1100000000000001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001010) (cross:=mixed_1100000000000001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001010) (ps:=profiles) box_1100000000000001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt175 pt171 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_1100000000000001011 : RayRectangle := box_110000000000000101.half true true

private theorem check_1100000000000001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001011 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1100000000000001011) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110000000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000101 :=
  adaptiveCornerCheck_split box_110000000000000101 true check_1100000000000001010 check_1100000000000001011

private theorem check_11000000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000010 :=
  adaptiveCornerCheck_split box_11000000000000010 false check_110000000000000100 check_110000000000000101

private def box_11000000000000011 : RayRectangle := box_1100000000000001.half false true

private theorem check_11000000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000011 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_11000000000000011) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1100000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_split box_1100000000000001 false check_11000000000000010 check_11000000000000011

private theorem check_110000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def box_11000000000000100 : RayRectangle := box_1100000000000010.half true false

private def box_110000000000001000 : RayRectangle := box_11000000000000100.half true false

private def pw737 := cornerPower qLo qHi (33404133/33554432:ℚ) (9929098488216,9929098488220) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (215835/33554432:ℚ) (3360096673,3360096676) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (412443/33554432:ℚ) (9377992913,9377992916) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (33076453/33554432:ℚ) (9775166454272,9775166454277) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw169,pw205,![pw737,pw738,pw739,pw740]⟩

private def pw741 := cornerPower qLo qHi (4188187/4194304:ℚ) (9976894666612,9976894666615) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (14309/4194304:ℚ) (1229751265,1229751268) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (71653/4194304:ℚ) (15801445516,15801445520) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (4114459/4194304:ℚ) (9699962505212,9699962505217) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw157,pw205,![pw741,pw742,pw743,pw744]⟩

private def shift_110000000000001000 : Fin 3 → ℚ := ![(36003/131072:ℚ), (1717/32768:ℚ), (-16494503/16777216:ℚ)]

private def mixed_110000000000001000 : ℚ := (-3147/128:ℚ)

private def form_110000000000001000 : CornerBilinear := cornerBilinearOf 2 shift_110000000000001000 mixed_110000000000001000

private theorem check_110000000000001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000001000) (cross:=mixed_110000000000001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000001000) (ps:=profiles) box_110000000000001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt177 pt38 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap20Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_110000000000001001 : RayRectangle := box_11000000000000100.half true true

private def box_1100000000000010010 : RayRectangle := box_110000000000001001.half false false

private def pw745 := cornerPower qLo qHi (2091117/2097152:ℚ) (9954427744698,9954427744702) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (10131/2097152:ℚ) (2134333895,2134333898) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (30611/2097152:ℚ) (12314060945,12314060948) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (2062445/2097152:ℚ) (9738967843675,9738967843679) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw727,pw205,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower qLo qHi (33496707/33554432:ℚ) (9972746993998,9972746994001) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (188797/33554432:ℚ) (2717834466,2717834470) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (450941/33554432:ℚ) (10802800812,10802800816) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (32972419/33554432:ℚ) (9726480953609,9726480953614) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw727,pw179,![pw749,pw750,pw751,pw752]⟩

private def shift_1100000000000010010 : Fin 3 → ℚ := ![(7385/32768:ℚ), (713/8192:ℚ), (-16489523/16777216:ℚ)]

private def mixed_1100000000000010010 : ℚ := (-2973/128:ℚ)

private def form_1100000000000010010 : CornerBilinear := cornerBilinearOf 2 shift_1100000000000010010 mixed_1100000000000010010

private theorem check_1100000000000010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010010) (cross:=mixed_1100000000000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010010) (ps:=profiles) box_1100000000000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt177 pt169 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw97,pw97,pw101] (by decide +kernel) (gx:=gap65Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1100000000000010011 : RayRectangle := box_110000000000001001.half false true

private theorem check_1100000000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010011 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1100000000000010011) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110000000000001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001001 :=
  adaptiveCornerCheck_split box_110000000000001001 false check_1100000000000010010 check_1100000000000010011

private theorem check_11000000000000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000100 :=
  adaptiveCornerCheck_split box_11000000000000100 true check_110000000000001000 check_110000000000001001

private def box_11000000000000101 : RayRectangle := box_1100000000000010.half true true

private theorem check_11000000000000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_11000000000000101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1100000000000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_split box_1100000000000010 true check_11000000000000100 check_11000000000000101

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private theorem check_1100000000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1100000000000011) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private theorem check_11000000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_11000000000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1100000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private theorem check_1100000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1100000000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private theorem check_110000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_110000000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_11000000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private theorem check_11000000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_11000000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1100000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1100000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_110000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_11000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_11000001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1100001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_110001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_11001) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_monotone (r:=box_1101) (main:=2) (le_trans (show (3 / 2 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) qTwo hOmitted (by decide +kernel)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def pw753 := cornerPower qLo qHi (9751781/8388608:ℚ) (12695420787783,12695420787806) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (2831131/8388608:ℚ) (1787828031843,1787828031867) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (1363173/8388608:ℚ) (561363791071,561363791085) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (5557477/8388608:ℚ) (5207020970269,5207020970295) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw753,pw754,pw755,pw756]⟩

private def pw757 := cornerPower qLo qHi (2873193/2097152:ℚ) (16470988894298,16470988894356) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (1321111/2097152:ℚ) (4807429501967,4807429501994) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (776041/2097152:ℚ) (2068711749368,2068711749393) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw757,pw758,pw759,pw759]⟩

private def pw760 := cornerPower qLo qHi (3450137/2097152:ℚ) (22012992551286,22012992551405) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (304409/2097152:ℚ) (469383851610,469383851623) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (744167/2097152:ℚ) (1935668858881,1935668858905) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw760,pw761,pw762,pw761]⟩

private def pw763 := cornerPower qLo qHi (66169497/33554432:ℚ) (29337157251162,29337157251377) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (939367/33554432:ℚ) (34569142307,34569142311) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw763,pw764,pw764,pw764]⟩

private def gap66Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap66 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111 : Fin 3 → ℚ := ![(4585489/16777216:ℚ), (356161/2097152:ℚ), (-1908243/2097152:ℚ)]

private def mixed_111 : ℚ := (-4003341/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt182 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw443,pw284,pw119] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)], ![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)], ![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaLowerHigh21MonotoneChart
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(607/7920:ℚ), (7313/15840:ℚ), (7313/15840:ℚ), (0:ℚ)], ![(607/8000:ℚ), (7313/16000:ℚ), (7313/16000:ℚ), (1/100:ℚ)], ![(607/7920:ℚ), (911/1980:ℚ), (1223/2640:ℚ), (0:ℚ)], ![(607/8000:ℚ), (911/2000:ℚ), (3669/8000:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (31/66:ℚ), (31/66:ℚ), (0:ℚ)], ![(3/50:ℚ), (93/200:ℚ), (93/200:ℚ), (1/100:ℚ)], ![(59/880:ℚ), (911/1980:ℚ), (749/1584:ℚ), (0:ℚ)], ![(531/8000:ℚ), (911/2000:ℚ), (749/1600:ℚ), (1/100:ℚ)], ![(2/33:ℚ), (739/1584:ℚ), (749/1584:ℚ), (0:ℚ)], ![(3/50:ℚ), (739/1600:ℚ), (749/1600:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(7313/15840:ℚ), (7313/15840:ℚ), (607/7920:ℚ)], ![(1919855117/4194304000:ℚ), (3829845719/8388608000:ℚ), (719052047/8388608000:ℚ)], ![(1223/2640:ℚ), (911/1980:ℚ), (607/7920:ℚ)], ![(3849423029/8388608000:ℚ), (955033231/2097152000:ℚ), (719052047/8388608000:ℚ)], ![(31/66:ℚ), (31/66:ℚ), (2/33:ℚ)], ![(97453499/209715200:ℚ), (780897163/1677721600:ℚ), (23439289/335544320:ℚ)], ![(749/1584:ℚ), (911/1980:ℚ), (59/880:ℚ)], ![(782755681/1677721600:ℚ), (1917686237/4194304000:ℚ), (639457121/8388608000:ℚ)], ![(749/1584:ℚ), (739/1584:ℚ), (2/33:ℚ)], ![(157026887/335544320:ℚ), (775390709/1677721600:ℚ), (14649557/209715200:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaLowerHigh21MonotoneChart.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

