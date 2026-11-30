-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_two_cubes_chart_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T10:47:37.461992+00:00
-- url     : https://prove2.me/submissions/8ffef8dc-266d-4024-9d0a-b82f16cb147a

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCentralCornerChart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1148635/4194304:ℚ), (34357/262144:ℚ), (-382583/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(7/20:ℚ), (27/80:ℚ), (3/16:ℚ), (1/8:ℚ)] ![(292143257/1000000000:ℚ), (44136353/125000000:ℚ), (354765919/1000000000:ℚ)],
  cornerProfileOf 1 ![(7/20:ℚ), (21/80:ℚ), (21/80:ℚ), (1/8:ℚ)] ![(327922867/1000000000:ℚ), (327922867/1000000000:ℚ), (172077133/500000000:ℚ)],
  cornerProfileOf 1 ![(7/20:ℚ), (21/80:ℚ), (3/16:ℚ), (1/5:ℚ)] ![(320111897/1000000000:ℚ), (335847377/1000000000:ℚ), (172020363/500000000:ℚ)],
  cornerProfileOf 1 ![(11/40:ℚ), (27/80:ℚ), (21/80:ℚ), (1/8:ℚ)] ![(163156769/500000000:ℚ), (170565973/500000000:ℚ), (83138629/250000000:ℚ)],
  cornerProfileOf 1 ![(11/40:ℚ), (27/80:ℚ), (3/16:ℚ), (1/5:ℚ)] ![(39578947/125000000:ℚ), (346081941/1000000000:ℚ), (337286483/1000000000:ℚ)],
  cornerProfileOf 1 ![(11/40:ℚ), (21/80:ℚ), (21/80:ℚ), (1/5:ℚ)] ![(335014151/1000000000:ℚ), (66343351/200000000:ℚ), (166634547/500000000:ℚ)]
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (994491/2097152:ℚ) (3064969123569,3064969123597) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (3199813/2097152:ℚ) (19535845051896,19535845051987) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3379041/16777216:ℚ) (788828690504,788828690521) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (11767649/16777216:ℚ) (5699909036662,5699909036686) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (21786783/16777216:ℚ) (15130413101657,15130413101702) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4910259/16777216:ℚ) (1426393823672,1426393823694) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (20255565/16777216:ℚ) (13479963302712,13479963302742) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (13298867/16777216:ℚ) (6919408289744,6919408289765) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (83343/4194304:ℚ) (20078230555,20078230559) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2180495/4194304:ℚ) (3545720764785,3545720764813) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4110961/4194304:ℚ) (9686895138000,9686895138005) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw15 := cornerPower qLo qHi (2181195/33554432:ℚ) (131389816981,131389816987) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (27347019/33554432:ℚ) (7230895599038,7230895599057) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (39761845/33554432:ℚ) (13086939791699,13086939791726) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw15,pw16,pw17,pw15]⟩

private def pw18 := cornerPower qLo qHi (3910143/33554432:ℚ) (331395620473,331395620483) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (21255681/33554432:ℚ) (4850000344955,4850000344981) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (29075967/33554432:ℚ) (7968753814394,7968753814409) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (12867073/33554432:ℚ) (2188907750409,2188907750435) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw18,pw19,pw20,pw21]⟩

private def pw22 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_leaf box_00010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw24 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (598923/8388608:ℚ) (152450030434,152450030442) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (7789685/8388608:ℚ) (8892251749549,8892251749559) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (8987531/8388608:ℚ) (11155021742709,11155021742720) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw25,pw26,pw27,pw25]⟩

private def pw28 := cornerPower qLo qHi (4243515/16777216:ℚ) (1131844206844,1131844206864) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (12533701/16777216:ℚ) (6299113766272,6299113766295) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (12632123/16777216:ℚ) (6377692773379,6377692773401) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (4145093/16777216:ℚ) (1090519827055,1090519827074) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw28,pw29,pw30,pw31]⟩

private def gap2Cap : ℚ := pw22.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_leaf box_00011 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw32 := cornerPower qLo qHi (932295/8388608:ℚ) (307418044214,307418044224) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (7456313/8388608:ℚ) (8296676823531,8296676823544) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (9320903/8388608:ℚ) (11817910685225,11817910685241) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw32,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (2712297/16777216:ℚ) (556785827723,556785827737) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5676311/16777216:ℚ) (1794863858452,1794863858476) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (11100905/16777216:ℚ) (5196593344187,5196593344213) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (14064919/16777216:ℚ) (7561698459342,7561698459359) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw13.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw39 := cornerPower qLo qHi (2378925/33554432:ℚ) (150762389299,150762389306) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (14398291/33554432:ℚ) (2615911523905,2615911523932) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (27544749/33554432:ℚ) (7313936145807,7313936145825) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (22786899/33554432:ℚ) (5415316067671,5415316067696) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (1738953/8388608:ℚ) (825721072794,825721072811) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (4552503/8388608:ℚ) (3795666905939,3795666905967) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (5933257/8388608:ℚ) (5775994977005,5775994977029) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw44]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw46 := cornerPower qLo qHi (12397173/67108864:ℚ) (687856430457,687856430473) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (46323083/67108864:ℚ) (5557108585148,5557108585173) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (54340213/67108864:ℚ) (7156894808405,7156894808424) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (21157259/67108864:ℚ) (1604818162871,1604818162894) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (18488511/67108864:ℚ) (1296028172911,1296028172932) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (40231745/67108864:ℚ) (4444305149540,4444305149567) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (43654335/67108864:ℚ) (5058296400916,5058296400942) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (31843137/67108864:ℚ) (3067934861747,3067934861775) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw56 := cornerPower qLo qHi (11532699/33554432:ℚ) (1840197269187,1840197269211) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (22021733/33554432:ℚ) (5129947215008,5129947215034) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (19921307/33554432:ℚ) (4376366356064,4376366356091) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (13633125/33554432:ℚ) (2399025284902,2399025284928) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw56,pw57,pw58,pw59]⟩

private def gap5Cap : ℚ := pw54.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt7 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw60 := cornerPower qLo qHi (10001481/33554432:ℚ) (1468277260136,1468277260158) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (15164343/33554432:ℚ) (2839911202618,2839911202645) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (18390089/33554432:ℚ) (3855330264493,3855330264520) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (23552951/33554432:ℚ) (5706686715583,5706686715608) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw60,pw61,pw62,pw63]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt9 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw64 := cornerPower qLo qHi (16957293/67108864:ℚ) (1130072671725,1130072671744) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (33374355/67108864:ℚ) (3305024409968,3305024409995) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (42123117/67108864:ℚ) (4779984147748,4779984147774) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (41762963/67108864:ℚ) (4715370466126,4715370466153) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (5383545/16777216:ℚ) (1650368050160,1650368050183) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (9296519/16777216:ℚ) (3922982332883,3922982332911) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (9577849/16777216:ℚ) (4112802471318,4112802471345) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw68,pw69,pw70,pw69]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt13 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw71 := cornerPower qLo qHi (26111067/67108864:ℚ) (2239939421199,2239939421224) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (40997797/67108864:ℚ) (4579175933418,4579175933445) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (34499675/67108864:ℚ) (3483385147856,3483385147884) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (32609189/67108864:ℚ) (3185734136123,3185734136150) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw71,pw72,pw73,pw74]⟩

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw75 := cornerPower qLo qHi (24579849/67108864:ℚ) (2035346171775,2035346171800) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (34140407/67108864:ℚ) (3426066319045,3426066319073) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (32968457/67108864:ℚ) (3241542867754,3241542867781) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (42529015/67108864:ℚ) (4853192816267,4853192816294) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw75,pw76,pw77,pw78]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt15 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw79 := cornerPower qLo qHi (47645247/134217728:ℚ) (1936864507970,1936864507995) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (78183873/134217728:ℚ) (4246399667229,4246399667257) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (72811071/134217728:ℚ) (3793273922215,3793273922243) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (69795265/134217728:ℚ) (3547285406250,3547285406278) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw22,pw54,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (46114029/134217728:ℚ) (1839137279559,1839137279583) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (71326483/134217728:ℚ) (3671420811703,3671420811731) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (71279853/134217728:ℚ) (3667617300455,3667617300483) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (79715091/134217728:ℚ) (4378966131734,4378966131761) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw54,pw22,![pw83,pw84,pw85,pw86]⟩

private def pw87 := cornerPower qLo qHi (12672729/33554432:ℚ) (2136738935466,2136738935491) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (18784551/33554432:ℚ) (3987219709481,3987219709509) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16867033/33554432:ℚ) (3361661297930,3361661297958) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw87,pw88,pw89,pw88]⟩

private def pw90 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw91.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw91 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw92 := cornerPower qLo qHi (55267803/134217728:ℚ) (2450497274768,2450497274794) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (78949925/134217728:ℚ) (4312533250506,4312533250534) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (63656411/134217728:ℚ) (3065655080646,3065655080673) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (70561317/134217728:ℚ) (3609192047987,3609192048015) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw54,pw24,![pw92,pw93,pw94,pw95]⟩

private def gap7Cap : ℚ := pw90.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw90 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw96 := cornerPower qLo qHi (53736585/134217728:ℚ) (2343766234219,2343766234245) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (72092535/134217728:ℚ) (3734114047122,3734114047150) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (62125193/134217728:ℚ) (2949600959556,2949600959583) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (80481143/134217728:ℚ) (4445850654430,4445850654457) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw24,pw54,![pw96,pw97,pw98,pw99]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def box_001111111100 : RayRectangle := box_00111111110.half true false

private def pw100 := cornerPower qLo qHi (105958719/268435456:ℚ) (2291635805581,2291635805606) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (154088129/268435456:ℚ) (4148699562922,4148699562950) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (131124543/268435456:ℚ) (3212399731066,3212399731094) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (145699521/268435456:ℚ) (3796469109951,3796469109979) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw54,pw90,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (104427501/268435456:ℚ) (2239369512054,2239369512079) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (147230739/268435456:ℚ) (3859901157008,3859901157036) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (129593325/268435456:ℚ) (3153146322913,3153146322940) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (155619347/268435456:ℚ) (4214232182696,4214232182723) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw90,pw54,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (27251097/67108864:ℚ) (2396912494455,2396912494481) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (37760615/67108864:ℚ) (4019482593101,4019482593129) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (31445401/67108864:ℚ) (3007421408714,3007421408741) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw90,pw90,![pw108,pw109,pw110,pw109]⟩

private def pw111 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw112.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw112 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111100 : CornerCheck form profiles criticalQ box_001111111100 :=
  cornerCheck_leaf box_001111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_001111111101 : RayRectangle := box_00111111110.half true true

private def pw113 := cornerPower qLo qHi (113581275/268435456:ℚ) (2558373699449,2558373699476) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (154854181/268435456:ℚ) (4181437450396,4181437450423) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (121969883/268435456:ℚ) (2864257253947,2864257253974) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (146465573/268435456:ℚ) (3828154995355,3828154995383) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw90,pw24,![pw113,pw114,pw115,pw116]⟩

private def gap9Cap : ℚ := pw111.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111101 : CornerCheck form profiles criticalQ box_001111111101 :=
  cornerCheck_leaf box_001111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt23 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_split box_00111111110 true check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw117 := cornerPower qLo qHi (112050057/268435456:ℚ) (2503924158396,2503924158422) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (147996791/268435456:ℚ) (3891780904073,3891780904100) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (120438665/268435456:ℚ) (2807474683348,2807474683375) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (156385399/268435456:ℚ) (4247159513163,4247159513190) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw24,pw90,![pw117,pw118,pw119,pw120]⟩

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt24 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def pw121 := cornerPower qLo qHi (221054445/536870912:ℚ) (2450202705963,2450202705989) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (299039251/536870912:ℚ) (3955441543026,3955441543053) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (246220269/536870912:ℚ) (2906813508914,2906813508941) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (307427859/536870912:ℚ) (4132742376737,4132742376765) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw111,pw90,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (230208219/536870912:ℚ) (2612952694185,2612952694212) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (306662693/536870912:ℚ) (4116451164819,4116451164846) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (238596827/536870912:ℚ) (2765463615759,2765463615786) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (298274085/536870912:ℚ) (3939412183383,3939412183411) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw111,pw24,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw130.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw130 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt28 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def pw131 := cornerPower qLo qHi (227787/524288:ℚ) (2667955728156,2667955728182) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (296501/524288:ℚ) (4051841336432,4051841336460) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw24,pw24,![pw131,pw132,pw131,pw132]⟩

private def gap11Cap : ℚ := pw129.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_leaf box_0011111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_split box_001111111111 false check_0011111111110 check_0011111111111

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 true check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 false check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def pw133 := cornerPower qLo qHi (1181079/16777216:ℚ) (149081691853,149081691860) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (9569687/16777216:ℚ) (4107248838331,4107248838359) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (23984745/16777216:ℚ) (17620177811544,17620177811614) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw133,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (2878983/8388608:ℚ) (1835958663372,1835958663396) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1315321/8388608:ℚ) (530453124950,530453124964) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (9703929/8388608:ℚ) (12596825065714,12596825065737) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw136,pw137,pw136,pw138]⟩

private def gap12Cap : ℚ := pw13.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt9 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def pw139 := cornerPower qLo qHi (8470263/33554432:ℚ) (1128302160961,1128302160981) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (8306953/33554432:ℚ) (1094017670801,1094017670821) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (16858871/33554432:ℚ) (3359083378343,3359083378371) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (33472777/33554432:ℚ) (9961457262496,9961457262500) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (6523575/16777216:ℚ) (2237660105781,2237660105807) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (6059337/16777216:ℚ) (1990578667511,1990578667535) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (14447945/16777216:ℚ) (7890672809154,7890672809170) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw143,pw144,pw143,pw145]⟩

private def gap13Cap : ℚ := pw22.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_leaf box_010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt15 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw146 := cornerPower qLo qHi (23048631/67108864:ℚ) (1838077515357,1838077515381) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (27283017/67108864:ℚ) (2401363916785,2401363916811) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (31437239/67108864:ℚ) (3006184266122,3006184266149) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (52448841/67108864:ℚ) (6766113636578,6766113636598) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw146,pw147,pw148,pw149]⟩

private def pw150 := cornerPower qLo qHi (13812759/33554432:ℚ) (2449319077966,2449319077992) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (15547369/33554432:ℚ) (2954439808214,2954439808242) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (23935977/33554432:ℚ) (5854475726917,5854475726941) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw150,pw151,pw150,pw152]⟩

private def gap14Cap : ℚ := pw54.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw54 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_leaf box_01010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt19 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def box_0101010100 : RayRectangle := box_010101010.half true false

private def pw153 := cornerPower qLo qHi (52205367/134217728:ℚ) (2238799656434,2238799656459) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (65235145/134217728:ℚ) (3187032350891,3187032350919) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (60593975/134217728:ℚ) (2835208190806,2835208190833) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (90400969/134217728:ℚ) (5345177265837,5345177265863) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw54,pw22,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (28391127/67108864:ℚ) (2557775132344,2557775132371) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (34523433/67108864:ℚ) (3487187942013,3487187942041) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (42912041/67108864:ℚ) (4922652139133,4922652139159) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw157,pw158,pw157,pw159]⟩

private def gap15Cap : ℚ := pw90.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw90 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010100 : CornerCheck form profiles criticalQ box_0101010100 :=
  cornerCheck_leaf box_0101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt24 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101010101 : RayRectangle := box_010101010.half true true

private def box_01010101010 : RayRectangle := box_0101010101.half false false

private def box_010101010100 : RayRectangle := box_01010101010.half true false

private def pw160 := cornerPower qLo qHi (110518839/268435456:ℚ) (2449908150227,2449908150253) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (141139401/268435456:ℚ) (3609871725286,3609871725314) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (118907447/268435456:ℚ) (2751112847599,2751112847626) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (166305225/268435456:ℚ) (4682011025268,4682011025295) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw90,pw54,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (57547863/134217728:ℚ) (2612651063288,2612651063315) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (72475561/134217728:ℚ) (3765607362320,3765607362348) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (80864169/134217728:ℚ) (4479433051445,4479433051473) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw90,pw90,![pw164,pw165,pw164,pw166]⟩

private def gap16Cap : ℚ := pw111.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101010100 : CornerCheck form profiles criticalQ box_010101010100 :=
  cornerCheck_leaf box_010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt29 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_010101010101 : RayRectangle := box_01010101010.half true true

private def box_0101010101010 : RayRectangle := box_010101010101.half false false

private def pw167 := cornerPower qLo qHi (227145783/536870912:ℚ) (2558074409435,2558074409462) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (292947913/536870912:ℚ) (3828502295999,3828502296027) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (235534391/536870912:ℚ) (2709416541533,2709416541560) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (318113737/536870912:ℚ) (4362725754890,4362725754918) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw111,pw90,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (236299557/536870912:ℚ) (2723380494444,2723380494471) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (300571355/536870912:ℚ) (3987609528027,3987609528054) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (227910949/536870912:ℚ) (2571745735193,2571745735219) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (308959963/536870912:ℚ) (4165433849743,4165433849771) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw111,pw24,![pw171,pw172,pw173,pw174]⟩

private def gap17Cap : ℚ := pw129.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101010 : CornerCheck form profiles criticalQ box_0101010101010 :=
  cornerCheck_leaf box_0101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt32 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0101010101011 : RayRectangle := box_010101010101.half false true

private def pw175 := cornerPower qLo qHi (119672613/268435456:ℚ) (2779224728373,2779224728400) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (148762843/268435456:ℚ) (3923757324733,3923757324761) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (111284005/268435456:ℚ) (2476846181146,2476846181172) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (157151451/268435456:ℚ) (4280181330224,4280181330252) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw90,pw24,![pw175,pw176,pw177,pw178]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw130.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw130 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010101011 : CornerCheck form profiles criticalQ box_0101010101011 :=
  cornerCheck_leaf box_0101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_010101010101 : CornerCheck form profiles criticalQ box_010101010101 :=
  cornerCheck_split box_010101010101 false check_0101010101010 check_0101010101011

private theorem check_01010101010 : CornerCheck form profiles criticalQ box_01010101010 :=
  cornerCheck_split box_01010101010 true check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half false true

private def pw179 := cornerPower qLo qHi (61359141/134217728:ℚ) (2892162743861,2892162743888) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (72858587/134217728:ℚ) (3797198189052,3797198189079) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (52970533/134217728:ℚ) (2291030708233,2291030708259) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (81247195/134217728:ℚ) (4513108626764,4513108626792) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw54,pw24,![pw179,pw180,pw181,pw182]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw112.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw112 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010101011 : CornerCheck form profiles criticalQ box_01010101011 :=
  cornerCheck_leaf box_01010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt45 pt40 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_0101010101 : CornerCheck form profiles criticalQ box_0101010101 :=
  cornerCheck_split box_0101010101 false check_01010101010 check_01010101011

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_split box_010101010 true check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half false true

private def pw183 := cornerPower qLo qHi (32202405/67108864:ℚ) (3122977135379,3122977135406) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (34906459/67108864:ℚ) (3548707537925,3548707537953) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (23813797/67108864:ℚ) (1935727220897,1935727220921) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (43295067/67108864:ℚ) (4992475080544,4992475080571) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw183,pw184,pw185,pw186]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw91.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw91 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_leaf box_010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt46 pt38 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private def pw187 := cornerPower qLo qHi (30671187/67108864:ℚ) (2890910228390,2890910228417) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (28049069/67108864:ℚ) (2509104967447,2509104967473) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (22282579/67108864:ℚ) (1742196271448,1742196271472) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (53214893/67108864:ℚ) (6923413457598,6923413457618) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw187,pw188,pw189,pw190]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010110 : CornerCheck form profiles criticalQ box_01010110 :=
  cornerCheck_leaf box_01010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt38 pt36 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private def pw191 := cornerPower qLo qHi (17624037/33554432:ℚ) (3603910198571,3603910198599) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (15930395/33554432:ℚ) (3070630975483,3070630975510) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (9235429/33554432:ℚ) (1294067393657,1294067393677) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (24319003/33554432:ℚ) (6003654673801,6003654673825) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw191,pw192,pw193,pw194]⟩

private theorem check_01010111 : CornerCheck form profiles criticalQ box_01010111 :=
  cornerCheck_leaf box_01010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def pw195 := cornerPower qLo qHi (16092819/33554432:ℚ) (3120400287951,3120400287979) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (9073005/33554432:ℚ) (1258181497993,1258181498014) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (7704211/33554432:ℚ) (970900068779,970900068797) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (34238829/33554432:ℚ) (10325201937100,10325201937105) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw195,pw196,pw197,pw198]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw23.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010110 : CornerCheck form profiles criticalQ box_010110 :=
  cornerCheck_leaf box_010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt34 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_010111 : RayRectangle := box_01011.half true true

private def pw199 := cornerPower qLo qHi (10334853/16777216:ℚ) (4639799104929,4639799104956) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (6442363/16777216:ℚ) (2193669421662,2193669421687) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1946245/16777216:ℚ) (329027425624,329027425635) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (14830971/16777216:ℚ) (8224789020119,8224789020133) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw199,pw200,pw201,pw202]⟩

private theorem check_010111 : CornerCheck form profiles criticalQ box_010111 :=
  cornerCheck_leaf box_010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def pw203 := cornerPower qLo qHi (1056687/4194304:ℚ) (1124764214187,1124764214207) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (7331921/4194304:ℚ) (24235117618945,24235117619092) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw203,pw203,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (8803635/16777216:ℚ) (3598477419530,3598477419558) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (415027/16777216:ℚ) (28413859548,28413859552) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (24750797/16777216:ℚ) (18520448338460,18520448338540) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw205,pw206,pw206,pw207]⟩

private def gap23Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_leaf box_0110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half true true

private def pw208 := cornerPower qLo qHi (6690261/8388608:ℚ) (6986866474561,6986866474581) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1698347/8388608:ℚ) (795370371566,795370371583) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (10086955/8388608:ℚ) (13393936560934,13393936560963) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw208,pw209,pw209,pw210]⟩

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw211 := cornerPower qLo qHi (6972579/33554432:ℚ) (828878009451,828878009467) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (34970461/33554432:ℚ) (10677077626333,10677077626341) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (32138403/33554432:ℚ) (9339435503670,9339435503678) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw211,pw212,pw213,pw211]⟩

private def pw214 := cornerPower qLo qHi (13063917/33554432:ℚ) (2242219592954,2242219592979) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (28879123/33554432:ℚ) (7883417121178,7883417121194) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (21452525/33554432:ℚ) (4921381103942,4921381103968) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3713299/33554432:ℚ) (305345655339,305345655349) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw214,pw215,pw216,pw217]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt55 pt7 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw218 := cornerPower qLo qHi (5774733/16777216:ℚ) (1844439481289,1844439481313) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (19391091/16777216:ℚ) (12579580665943,12579580665965) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (14163341/16777216:ℚ) (7645737367221,7645737367238) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw218,pw219,pw220,pw218]⟩

private def pw221 := cornerPower qLo qHi (4410201/8388608:ℚ) (3609346001885,3609346001912) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (8172711/8388608:ℚ) (9595161027576,9595161027581) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (215897/8388608:ℚ) (30254639616,30254639620) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw221,pw222,pw221,pw223]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt57 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def pw224 := cornerPower qLo qHi (2587905/4194304:ℚ) (4651735555740,4651735555767) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (5800703/4194304:ℚ) (16718432991217,16718432991278) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw224,pw225,pw224,pw224]⟩

private def pw226 := cornerPower qLo qHi (13397289/16777216:ℚ) (7000748181049,7000748181069) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (20157143/16777216:ℚ) (13376297034653,13376297034682) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (5008681/16777216:ℚ) (1471974198415,1471974198437) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw226,pw227,pw228,pw228]⟩

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_leaf box_1001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt59 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def box_1010000 : RayRectangle := box_101000.half true false

private def box_10100000 : RayRectangle := box_1010000.half false false

private def pw229 := cornerPower qLo qHi (21550947/67108864:ℚ) (1652405212812,1652405212835) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (53946525/67108864:ℚ) (7074887549147,7074887549166) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (46716771/67108864:ℚ) (5632149743600,5632149743624) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (12003485/67108864:ℚ) (653557893930,653557893945) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (20019729/67108864:ℚ) (1470228427698,1470228427720) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (47089135/67108864:ℚ) (5703467590548,5703467590573) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (45185553/67108864:ℚ) (5342378932231,5342378932257) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (21923311/67108864:ℚ) (1697885259686,1697885259709) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw233,pw24,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (3074577/8388608:ℚ) (2037547171869,2037547171894) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (6362607/8388608:ℚ) (6452345910089,6452345910111) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (5171729/8388608:ℚ) (4645923602631,4645923602658) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2168303/8388608:ℚ) (1171449833699,1171449833719) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw233,pw22,![pw238,pw239,pw240,pw241]⟩

private def pw242 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-3/8:ℚ) pw242.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw242 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10100000 : CornerCheck form profiles criticalQ box_10100000 :=
  cornerCheck_leaf box_10100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10100001 : RayRectangle := box_1010000.half false true

private def box_101000010 : RayRectangle := box_10100001.half true false

private def pw243 := cornerPower qLo qHi (44616345/134217728:ℚ) (1745368950545,1745368950568) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (97989991/134217728:ℚ) (6073646084699,6073646084723) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (86559385/134217728:ℚ) (4989665429590,4989665429616) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (39269735/134217728:ℚ) (1425683863932,1425683863953) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw233,pw54,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (50707683/134217728:ℚ) (2137859244123,2137859244148) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (91898653/134217728:ℚ) (5486210920454,5486210920480) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (75873507/134217728:ℚ) (4049240070054,4049240070081) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (49955613/134217728:ℚ) (2087822313886,2087822313911) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw247,pw248,pw249,pw250]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (-3/8:ℚ) (-1/4:ℚ) pw23.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101000010 : CornerCheck form profiles criticalQ box_101000010 :=
  cornerCheck_leaf box_101000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt64 pt14 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_101000011 : RayRectangle := box_10100001.half true true

private def pw251 := cornerPower qLo qHi (27642285/67108864:ℚ) (2451675680677,2451675680703) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (47855187/67108864:ℚ) (5851226075952,5851226075976) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (36030893/67108864:ℚ) (3731590025422,3731590025449) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (22689363/67108864:ℚ) (1792874498762,1792874498786) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw251,pw252,pw253,pw254]⟩

private theorem check_101000011 : CornerCheck form profiles criticalQ box_101000011 :=
  cornerCheck_leaf box_101000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt63 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_10100001 : CornerCheck form profiles criticalQ box_10100001 :=
  cornerCheck_split box_10100001 true check_101000010 check_101000011

private theorem check_1010000 : CornerCheck form profiles criticalQ box_1010000 :=
  cornerCheck_split box_1010000 false check_10100000 check_10100001

private def box_1010001 : RayRectangle := box_101000.half true true

private def box_10100010 : RayRectangle := box_1010001.half false false

private def pw255 := cornerPower qLo qHi (29173503/67108864:ℚ) (2670387859946,2670387859973) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (54712577/67108864:ℚ) (7234780683372,7234780683390) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (37562111/67108864:ℚ) (3986043799684,3986043799712) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (12769537/67108864:ℚ) (720889192887,720889192903) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw233,pw13,![pw255,pw256,pw257,pw258]⟩

private theorem check_10100010 : CornerCheck form profiles criticalQ box_10100010 :=
  cornerCheck_leaf box_10100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt56 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10100011 : RayRectangle := box_1010001.half false true

private def pw259 := cornerPower qLo qHi (8054793/16777216:ℚ) (3125554767771,3125554767798) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (12916727/16777216:ℚ) (6606933043012,6606933043033) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4528119/16777216:ℚ) (1254498244268,1254498244288) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw259,pw260,pw259,pw261]⟩

private theorem check_10100011 : CornerCheck form profiles criticalQ box_10100011 :=
  cornerCheck_leaf box_10100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1010001 : CornerCheck form profiles criticalQ box_1010001 :=
  cornerCheck_split box_1010001 false check_10100010 check_10100011

private theorem check_101000 : CornerCheck form profiles criticalQ box_101000 :=
  cornerCheck_split box_101000 true check_1010000 check_1010001

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half true false

private def pw262 := cornerPower qLo qHi (30704721/67108864:ℚ) (2895921491545,2895921491572) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (61569967/67108864:ℚ) (8723786352597,8723786352608) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (39093329/67108864:ℚ) (4246639413799,4246639413827) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (2849711/67108864:ℚ) (66905931982,66905931987) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw233,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (36796059/67108864:ℚ) (3857969021731,3857969021758) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (55478629/67108864:ℚ) (7395988796287,7395988796305) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (28407451/67108864:ℚ) (2560106433227,2560106433254) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (13535589/67108864:ℚ) (790626285055,790626285072) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw233,![pw266,pw267,pw268,pw269]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw23.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010010 : CornerCheck form profiles criticalQ box_1010010 :=
  cornerCheck_leaf box_1010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt69 pt68 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1010011 : RayRectangle := box_101001.half true true

private def pw270 := cornerPower qLo qHi (20686473/33554432:ℚ) (4645765915479,4645765915506) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (29645175/33554432:ℚ) (8217421391486,8217421391500) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (12297865/33554432:ℚ) (2037430844890,2037430844915) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (4479351/33554432:ℚ) (411050462942,411050462954) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw270,pw271,pw272,pw273]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw242.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw242 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010011 : CornerCheck form profiles criticalQ box_1010011 :=
  cornerCheck_leaf box_1010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt58 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_101001 : CornerCheck form profiles criticalQ box_101001 :=
  cornerCheck_split box_101001 true check_1010010 check_1010011

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def box_101010000 : RayRectangle := box_10101000.half true false

private def box_1010100000 : RayRectangle := box_101010000.half false false

private def pw274 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (49176465/134217728:ℚ) (2036446562077,2036446562101) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (85041263/134217728:ℚ) (4851676598640,4851676598667) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (74342289/134217728:ℚ) (3920485971706,3920485971734) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (59875439/134217728:ℚ) (2782106095050,2782106095077) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw274,pw24,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (6719169/16777216:ℚ) (2344925433802,2344925433828) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (11106623/16777216:ℚ) (5200836499302,5200836499328) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (8816321/16777216:ℚ) (3606699532066,3606699532093) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (6912319/16777216:ℚ) (2452658513146,2452658513172) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw274,pw54,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-3/16:ℚ) pw283.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw283 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010100000 : CornerCheck form profiles criticalQ box_1010100000 :=
  cornerCheck_leaf box_1010100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt65 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1010100001 : RayRectangle := box_101010000.half false true

private def pw284 := cornerPower qLo qHi (56799021/134217728:ℚ) (2558972318245,2558972318271) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (85807315/134217728:ℚ) (4921127947689,4921127947716) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (65187629/134217728:ℚ) (3183353847466,3183353847493) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (60641491/134217728:ℚ) (2838732824285,2838732824312) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw22,pw54,![pw284,pw285,pw286,pw287]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (-3/16:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010100001 : CornerCheck form profiles criticalQ box_1010100001 :=
  cornerCheck_leaf box_1010100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt18 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_101010000 : CornerCheck form profiles criticalQ box_101010000 :=
  cornerCheck_split box_101010000 false check_1010100000 check_1010100001

private def box_101010001 : RayRectangle := box_10101000.half true true

private def box_1010100010 : RayRectangle := box_101010001.half false false

private def pw288 := cornerPower qLo qHi (58330239/134217728:ℚ) (2669171691812,2669171691838) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (92664705/134217728:ℚ) (5558871178565,5558871178590) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (66718847/134217728:ℚ) (3302681112713,3302681112740) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (50721665/134217728:ℚ) (2138793635136,2138793635161) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw274,pw22,![pw288,pw289,pw290,pw291]⟩

private theorem check_1010100010 : CornerCheck form profiles criticalQ box_1010100010 :=
  cornerCheck_leaf box_1010100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt66 pt73 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1010100011 : RayRectangle := box_101010001.half false true

private def box_10101000110 : RayRectangle := box_1010100011.half true false

private def pw292 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (112083591/268435456:ℚ) (2505111980634,2505111980661) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (181517689/268435456:ℚ) (5378754295463,5378754295488) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (137249415/268435456:ℚ) (3453455488649,3453455488677) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (106020217/268435456:ℚ) (2293744252127,2293744252153) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw274,pw292,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower qLo qHi (118174929/268435456:ℚ) (2724299394046,2724299394073) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (175426351/268435456:ℚ) (5095490843424,5095490843450) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (126563537/268435456:ℚ) (3037107563578,3037107563606) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (116706095/268435456:ℚ) (2670826120812,2670826120839) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw22,pw292,![pw297,pw298,pw299,pw300]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw91.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw91 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101000110 : CornerCheck form profiles criticalQ box_10101000110 :=
  cornerCheck_leaf box_10101000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt76 pt74 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_10101000111 : RayRectangle := box_1010100011.half true true

private def pw301 := cornerPower qLo qHi (15343977/33554432:ℚ) (2893415459559,2893415459587) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (22404759/33554432:ℚ) (5272084205272,5272084205297) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (14016151/33554432:ℚ) (2506728133775,2506728133801) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw301,pw302,pw301,pw303]⟩

private def pw304 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw304.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw304 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101000111 : CornerCheck form profiles criticalQ box_10101000111 :=
  cornerCheck_leaf box_10101000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt75 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1010100011 : CornerCheck form profiles criticalQ box_1010100011 :=
  cornerCheck_split box_1010100011 true check_10101000110 check_10101000111

private theorem check_101010001 : CornerCheck form profiles criticalQ box_101010001 :=
  cornerCheck_split box_101010001 false check_1010100010 check_1010100011

private theorem check_10101000 : CornerCheck form profiles criticalQ box_10101000 :=
  cornerCheck_split box_10101000 true check_101010000 check_101010001

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half true false

private def box_1010100100 : RayRectangle := box_101010010.half false false

private def pw305 := cornerPower qLo qHi (59861457/134217728:ℚ) (2781076459326,2781076459353) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (99522095/134217728:ℚ) (6224846249876,6224846249898) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (68250065/134217728:ℚ) (3423621257171,3423621257198) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (40801839/134217728:ℚ) (1514844700853,1514844700876) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw13,pw274,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (31453563/67108864:ℚ) (3008658739160,3008658739187) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (48238213/67108864:ℚ) (5925627195904,5925627195928) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (23072389/67108864:ℚ) (1841081366803,1841081366827) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw274,pw274,![pw309,pw310,pw309,pw311]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw55.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010100100 : CornerCheck form profiles criticalQ box_1010100100 :=
  cornerCheck_leaf box_1010100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt79 pt75 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1010100101 : RayRectangle := box_101010010.half false true

private def pw312 := cornerPower qLo qHi (65952795/134217728:ℚ) (3242780383065,3242780383092) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (93430757/134217728:ℚ) (5631883663874,5631883663898) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (57564187/134217728:ℚ) (2613825781808,2613825781835) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (51487717/134217728:ℚ) (2190217281028,2190217281053) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw22,pw274,![pw312,pw313,pw314,pw315]⟩

private theorem check_1010100101 : CornerCheck form profiles criticalQ box_1010100101 :=
  cornerCheck_leaf box_1010100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_101010010 : CornerCheck form profiles criticalQ box_101010010 :=
  cornerCheck_split box_101010010 false check_1010100100 check_1010100101

private def box_101010011 : RayRectangle := box_10101001.half true true

private def box_1010100110 : RayRectangle := box_101010011.half false false

private def pw316 := cornerPower qLo qHi (67484013/134217728:ℚ) (3362915541846,3362915541874) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (100288147/134217728:ℚ) (6300959796956,6300959796978) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (59095405/134217728:ℚ) (2724879681780,2724879681807) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (41567891/134217728:ℚ) (1560169701719,1560169701741) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw274,pw13,![pw316,pw317,pw318,pw319]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw283.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw283 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1010100110 : CornerCheck form profiles criticalQ box_1010100110 :=
  cornerCheck_leaf box_1010100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt68 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1010100111 : RayRectangle := box_101010011.half false true

private def pw320 := cornerPower qLo qHi (35264841/67108864:ℚ) (3606627722268,3606627722296) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (48621239/67108864:ℚ) (6000374699018,6000374699041) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (26876233/67108864:ℚ) (2344864174209,2344864174235) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (23455415/67108864:ℚ) (1889758667257,1889758667282) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw320,pw321,pw322,pw323]⟩

private theorem check_1010100111 : CornerCheck form profiles criticalQ box_1010100111 :=
  cornerCheck_leaf box_1010100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt82 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_101010011 : CornerCheck form profiles criticalQ box_101010011 :=
  cornerCheck_split box_101010011 false check_1010100110 check_1010100111

private theorem check_10101001 : CornerCheck form profiles criticalQ box_10101001 :=
  cornerCheck_split box_10101001 true check_101010010 check_101010011

private theorem check_1010100 : CornerCheck form profiles criticalQ box_1010100 :=
  cornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half true false

private def box_1010101000 : RayRectangle := box_101010100.half false false

private def box_10101010000 : RayRectangle := box_1010101000.half true false

private def pw324 := cornerPower qLo qHi (109021155/268435456:ℚ) (2397496883535,2397496883561) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (167802909/268435456:ℚ) (4749015949639,4749015949666) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (134186979/268435456:ℚ) (3332123042487,3332123042514) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (125859869/268435456:ℚ) (3010387897854,3010387897882) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw22,pw90,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (115112493/268435456:ℚ) (2613254337934,2613254337961) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (161711571/268435456:ℚ) (4478697017044,4478697017071) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (123501101/268435456:ℚ) (2921458359011,2921458359038) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (136545747/268435456:ℚ) (3425434854247,3425434854275) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw54,pw90,![pw328,pw329,pw330,pw331]⟩

private theorem check_10101010000 : CornerCheck form profiles criticalQ box_10101010000 :=
  cornerCheck_leaf box_10101010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt84 pt23 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_10101010001 : RayRectangle := box_1010101000.half true true

private def pw332 := cornerPower qLo qHi (29922345/67108864:ℚ) (2779841921446,2779841921473) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (41380823/67108864:ℚ) (4647167905416,4647167905443) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (32992215/67108864:ℚ) (3245246036776,3245246036803) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw332,pw333,pw332,pw334]⟩

private theorem check_10101010001 : CornerCheck form profiles criticalQ box_10101010001 :=
  cornerCheck_leaf box_10101010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt74 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1010101000 : CornerCheck form profiles criticalQ box_1010101000 :=
  cornerCheck_split box_1010101000 true check_10101010000 check_10101010001

private def box_1010101001 : RayRectangle := box_101010100.half false true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def box_101010100100 : RayRectangle := box_10101010010.half true false

private def pw335 := cornerPower qLo qHi (59079081/134217728:ℚ) (2723686781599,2723686781626) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (79332951/134217728:ℚ) (4345741301331,4345741301359) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (70944343/134217728:ℚ) (3640293381675,3640293381703) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw90,pw90,![pw335,pw336,pw335,pw337]⟩

private theorem check_101010100100 : CornerCheck form profiles criticalQ box_101010100100 :=
  cornerCheck_leaf box_101010100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt85 pt28 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_101010100101 : RayRectangle := box_10101010010.half true true

private def pw338 := cornerPower qLo qHi (122735049/268435456:ℚ) (2892789076683,2892789076710) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (162477623/268435456:ℚ) (4512370554877,4512370554905) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (114346441/268435456:ℚ) (2585744404266,2585744404292) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (137311799/268435456:ℚ) (3455943734556,3455943734584) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw90,pw54,![pw338,pw339,pw340,pw341]⟩

private theorem check_101010100101 : CornerCheck form profiles criticalQ box_101010100101 :=
  cornerCheck_leaf box_101010100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10101010010 : CornerCheck form profiles criticalQ box_10101010010 :=
  cornerCheck_split box_10101010010 true check_101010100100 check_101010100101

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def box_1010101001100 : RayRectangle := box_101010100110.half false false

private def pw342 := cornerPower qLo qHi (239361993/536870912:ℚ) (2779533318587,2779533318614) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (314286135/536870912:ℚ) (4279819436246,4279819436273) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (230973385/536870912:ℚ) (2626731360347,2626731360374) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (289120311/536870912:ℚ) (3749522064086,3749522064113) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw111,pw90,![pw342,pw343,pw344,pw345]⟩

private theorem check_1010101001100 : CornerCheck form profiles criticalQ box_1010101001100 :=
  cornerCheck_leaf box_1010101001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt87 pt31 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1010101001101 : RayRectangle := box_101010100110.half false true

private def pw346 := cornerPower qLo qHi (121203831/268435456:ℚ) (2835797087339,2835797087366) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (155620233/268435456:ℚ) (4214270211118,4214270211146) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (112815223/268435456:ℚ) (2531079137698,2531079137724) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (147231625/268435456:ℚ) (3859937972548,3859937972576) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw24,pw90,![pw346,pw347,pw348,pw349]⟩

private theorem check_1010101001101 : CornerCheck form profiles criticalQ box_1010101001101 :=
  cornerCheck_leaf box_1010101001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt89 pt32 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_101010100110 : CornerCheck form profiles criticalQ box_101010100110 :=
  cornerCheck_split box_101010100110 false check_1010101001100 check_1010101001101

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def pw350 := cornerPower qLo qHi (62890359/134217728:ℚ) (3007387832712,3007387832739) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (79715977/134217728:ℚ) (4379043272716,4379043272744) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (54501751/134217728:ℚ) (2396881615693,2396881615719) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (71327369/134217728:ℚ) (3671493094949,3671493094977) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw24,pw54,![pw350,pw351,pw352,pw353]⟩

private theorem check_101010100111 : CornerCheck form profiles criticalQ box_101010100111 :=
  cornerCheck_leaf box_101010100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10101010011 : CornerCheck form profiles criticalQ box_10101010011 :=
  cornerCheck_split box_10101010011 true check_101010100110 check_101010100111

private theorem check_1010101001 : CornerCheck form profiles criticalQ box_1010101001 :=
  cornerCheck_split box_1010101001 false check_10101010010 check_10101010011

private theorem check_101010100 : CornerCheck form profiles criticalQ box_101010100 :=
  cornerCheck_split box_101010100 false check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half true true

private def box_1010101010 : RayRectangle := box_101010101.half false false

private def box_10101010100 : RayRectangle := box_1010101010.half true false

private def pw354 := cornerPower qLo qHi (124266267/268435456:ℚ) (2950198515528,2950198515555) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (169335013/268435456:ℚ) (4817923711869,4817923711896) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (115877659/268435456:ℚ) (2640839568582,2640839568609) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (127391973/268435456:ℚ) (3068676461690,3068676461718) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw54,pw292,![pw354,pw355,pw356,pw357]⟩

private theorem check_10101010100 : CornerCheck form profiles criticalQ box_10101010100 :=
  cornerCheck_leaf box_10101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt77 pt86 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_10101010101 : RayRectangle := box_1010101010.half true true

private def pw358 := cornerPower qLo qHi (64421577/134217728:ℚ) (3124265853465,3124265853492) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (86573367/134217728:ℚ) (4990942944773,4990942944799) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (56032969/134217728:ℚ) (2504486660211,2504486660237) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (61407543/134217728:ℚ) (2895779555839,2895779555867) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw54,pw22,![pw358,pw359,pw360,pw361]⟩

private theorem check_10101010101 : CornerCheck form profiles criticalQ box_10101010101 :=
  cornerCheck_leaf box_10101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt78 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1010101010 : CornerCheck form profiles criticalQ box_1010101010 :=
  cornerCheck_split box_1010101010 true check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half false true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def pw362 := cornerPower qLo qHi (131888823/268435456:ℚ) (3242127083235,3242127083262) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (170101065/268435456:ℚ) (4852514805649,4852514805676) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (106722999/268435456:ℚ) (2317889760062,2317889760087) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (128158025/268435456:ℚ) (3097975192649,3097975192677) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw90,pw22,![pw362,pw363,pw364,pw365]⟩

private theorem check_10101010110 : CornerCheck form profiles criticalQ box_10101010110 :=
  cornerCheck_leaf box_10101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt93 pt88 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private def box_101010101110 : RayRectangle := box_10101010111.half true false

private def pw366 := cornerPower qLo qHi (1989249/4194304:ℚ) (3065621266145,3065621266173) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2598271/4194304:ℚ) (4681302408793,4681302408820) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1727105/4194304:ℚ) (2450466143005,2450466143031) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (2073983/4194304:ℚ) (3275154185563,3275154185591) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw90,pw292,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (130357605/268435456:ℚ) (3182670706943,3182670706970) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (163243675/268435456:ℚ) (4546137092429,4546137092456) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (105191781/268435456:ℚ) (2265401664747,2265401664773) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (138077851/268435456:ℚ) (3486552342411,3486552342439) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw24,pw292,![pw370,pw371,pw372,pw373]⟩

private theorem check_101010101110 : CornerCheck form profiles criticalQ box_101010101110 :=
  cornerCheck_leaf box_101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt95 pt91 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_101010101111 : RayRectangle := box_10101010111.half true true

private def pw374 := cornerPower qLo qHi (33733623/67108864:ℚ) (3361591328826,3361591328854) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (41763849/67108864:ℚ) (4715529021119,4715529021146) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (25345015/67108864:ℚ) (2136679742266,2136679742291) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (33375241/67108864:ℚ) (3305163474979,3305163475007) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw374,pw375,pw376,pw377]⟩

private theorem check_101010101111 : CornerCheck form profiles criticalQ box_101010101111 :=
  cornerCheck_leaf box_101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt94 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_10101010111 : CornerCheck form profiles criticalQ box_10101010111 :=
  cornerCheck_split box_10101010111 true check_101010101110 check_101010101111

private theorem check_1010101011 : CornerCheck form profiles criticalQ box_1010101011 :=
  cornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : CornerCheck form profiles criticalQ box_101010101 :=
  cornerCheck_split box_101010101 false check_1010101010 check_1010101011

private theorem check_10101010 : CornerCheck form profiles criticalQ box_10101010 :=
  cornerCheck_split box_10101010 true check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def box_10101011000 : RayRectangle := box_1010101100.half false false

private def pw378 := cornerPower qLo qHi (125797485/268435456:ℚ) (3008023261164,3008023261191) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (176192403/268435456:ℚ) (5130802853037,5130802853064) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (117408877/268435456:ℚ) (2696362263666,2696362263692) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (117472147/268435456:ℚ) (2698665627655,2698665627681) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw292,pw22,![pw378,pw379,pw380,pw381]⟩

private def pw382 := cornerPower qLo qHi (134951259/268435456:ℚ) (3362253411276,3362253411303) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (183815845/268435456:ℚ) (5487088025212,5487088025237) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (109785435/268435456:ℚ) (2424190503144,2424190503171) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (108318373/268435456:ℚ) (2373047576164,2373047576190) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw292,pw274,![pw382,pw383,pw384,pw385]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-3/32:ℚ) pw304.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw304 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101011000 : CornerCheck form profiles criticalQ box_10101011000 :=
  cornerCheck_leaf box_10101011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt81 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_10101011001 : RayRectangle := box_1010101100.half false true

private def pw386 := cornerPower qLo qHi (1078101/2097152:ℚ) (3483314254166,3483314254194) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (1412267/2097152:ℚ) (5343689058133,5343689058158) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (815957/2097152:ℚ) (2239879188515,2239879188540) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (887979/2097152:ℚ) (2561231661953,2561231661979) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw54,pw274,![pw386,pw387,pw388,pw389]⟩

private def gap35Cap : ℚ := cornerSeparatedError qHi (-3/32:ℚ) (-1/16:ℚ) pw91.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw91 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101011001 : CornerCheck form profiles criticalQ box_10101011001 :=
  cornerCheck_leaf box_10101011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt99 pt93 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1010101100 : CornerCheck form profiles criticalQ box_1010101100 :=
  cornerCheck_split box_1010101100 false check_10101011000 check_10101011001

private def box_1010101101 : RayRectangle := box_101010110.half true true

private def pw390 := cornerPower qLo qHi (73575351/134217728:ℚ) (3856575952027,3856575952055) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (94196809/134217728:ℚ) (5705247174861,5705247174885) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (48409527/134217728:ℚ) (1986338788480,1986338788505) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (52253769/134217728:ℚ) (2242090446026,2242090446051) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw390,pw391,pw392,pw393]⟩

private theorem check_1010101101 : CornerCheck form profiles criticalQ box_1010101101 :=
  cornerCheck_leaf box_1010101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_101010110 : CornerCheck form profiles criticalQ box_101010110 :=
  cornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private def box_1010101110 : RayRectangle := box_101010111.half true false

private def box_10101011100 : RayRectangle := box_1010101110.half false false

private def pw394 := cornerPower qLo qHi (141042597/268435456:ℚ) (3605948270471,3605948270499) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (177724507/268435456:ℚ) (5201696482042,5201696482068) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (99099557/268435456:ℚ) (2061003295294,2061003295319) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (119004251/268435456:ℚ) (2754663556198,2754663556225) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw90,pw274,![pw394,pw395,pw396,pw397]⟩

private theorem check_10101011100 : CornerCheck form profiles criticalQ box_10101011100 :=
  cornerCheck_leaf box_10101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt100 pt94 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_10101011101 : RayRectangle := box_1010101110.half false true

private def pw398 := cornerPower qLo qHi (72044133/134217728:ℚ) (3730141269261,3730141269289) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (87339419/134217728:ℚ) (5061120250898,5061120250924) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (46878309/134217728:ℚ) (1887682663977,1887682664001) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (62173595/134217728:ℚ) (2953244107065,2953244107093) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw24,pw274,![pw398,pw399,pw400,pw401]⟩

private theorem check_10101011101 : CornerCheck form profiles criticalQ box_10101011101 :=
  cornerCheck_leaf box_10101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt102 pt97 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1010101110 : CornerCheck form profiles criticalQ box_1010101110 :=
  cornerCheck_split box_1010101110 false check_10101011100 check_10101011101

private def box_1010101111 : RayRectangle := box_101010111.half true true

private def box_10101011110 : RayRectangle := box_1010101111.half false false

private def pw402 := cornerPower qLo qHi (150196371/268435456:ℚ) (3983854427249,3983854427277) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (185347949/268435456:ℚ) (5559752552634,5559752552659) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (91476115/268435456:ℚ) (1815428076518,1815428076542) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (109850477/268435456:ℚ) (2426467225850,2426467225876) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw90,pw13,![pw402,pw403,pw404,pw405]⟩

private theorem check_10101011110 : CornerCheck form profiles criticalQ box_10101011110 :=
  cornerCheck_leaf box_10101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt102 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_10101011111 : RayRectangle := box_1010101111.half false true

private def pw406 := cornerPower qLo qHi (19155255/33554432:ℚ) (4112651720509,4112651720537) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (22787785/33554432:ℚ) (5415649798429,5415649798454) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (10766647/33554432:ℚ) (1650260428433,1650260428456) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (14399177/33554432:ℚ) (2616166660429,2616166660456) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw406,pw407,pw408,pw409]⟩

private theorem check_10101011111 : CornerCheck form profiles criticalQ box_10101011111 :=
  cornerCheck_leaf box_10101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1010101111 : CornerCheck form profiles criticalQ box_1010101111 :=
  cornerCheck_split box_1010101111 false check_10101011110 check_10101011111

private theorem check_101010111 : CornerCheck form profiles criticalQ box_101010111 :=
  cornerCheck_split box_101010111 true check_1010101110 check_1010101111

private theorem check_10101011 : CornerCheck form profiles criticalQ box_10101011 :=
  cornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : CornerCheck form profiles criticalQ box_1010101 :=
  cornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : CornerCheck form profiles criticalQ box_101010 :=
  cornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def pw410 := cornerPower qLo qHi (622527/1048576:ℚ) (4376212109415,4376212109443) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (819265/1048576:ℚ) (6762866790023,6762866790044) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (360383/1048576:ℚ) (1840085234820,1840085234844) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (294977/1048576:ℚ) (1339627385986,1339627386007) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw22,pw233,![pw410,pw411,pw412,pw413]⟩

private theorem check_10101100 : CornerCheck form profiles criticalQ box_10101100 :=
  cornerCheck_leaf box_10101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt70 pt83 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_10101101 : RayRectangle := box_1010110.half true true

private def pw414 := cornerPower qLo qHi (44418615/67108864:ℚ) (5199375034053,5199375034079) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (56244681/67108864:ℚ) (7558504320930,7558504320947) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (19252791/67108864:ℚ) (1381963977284,1381963977305) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (14301641/67108864:ℚ) (862711650228,862711650245) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw414,pw415,pw416,pw417]⟩

private theorem check_10101101 : CornerCheck form profiles criticalQ box_10101101 :=
  cornerCheck_leaf box_10101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1010110 : CornerCheck form profiles criticalQ box_1010110 :=
  cornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private def box_10101110 : RayRectangle := box_1010111.half true false

private def box_101011100 : RayRectangle := box_10101110.half false false

private def pw418 := cornerPower qLo qHi (82729125/134217728:ℚ) (4644273947519,4644273947546) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (101820251/134217728:ℚ) (6454208387384,6454208387406) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (40786085/134217728:ℚ) (1513917766119,1513917766141) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (43099995/134217728:ℚ) (1652289825366,1652289825389) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw54,pw233,![pw418,pw419,pw420,pw421]⟩

private theorem check_101011100 : CornerCheck form profiles criticalQ box_101011100 :=
  cornerCheck_leaf box_101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt106 pt101 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_101011101 : RayRectangle := box_10101110.half false true

private def box_1010111010 : RayRectangle := box_101011101.half false false

private def box_10101110100 : RayRectangle := box_1010111010.half true false

private def pw422 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (39076119/67108864:ℚ) (4243676720689,4243676720717) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (49004265/67108864:ℚ) (6075467450134,6075467450157) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (22298903/67108864:ℚ) (1744219617839,1744219617863) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (23838441/67108864:ℚ) (1938903196184,1938903196208) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw54,pw422,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (159350145/268435456:ℚ) (4375482381102,4375482381129) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (192971391/268435456:ℚ) (5926529599096,5926529599120) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (83852673/268435456:ℚ) (1581546793953,1581546793976) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (100696703/268435456:ℚ) (2113897541422,2113897541447) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw90,pw422,![pw427,pw428,pw429,pw430]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw23.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101110100 : CornerCheck form profiles criticalQ box_10101110100 :=
  cornerCheck_leaf box_10101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt109 pt104 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_10101110101 : RayRectangle := box_1010111010.half true true

private def pw431 := cornerPower qLo qHi (168503919/268435456:ℚ) (4780499040766,4780499040793) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (200594833/268435456:ℚ) (6301882887159,6301882887182) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (76229231/268435456:ℚ) (1359790280830,1359790280851) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (91542929/268435456:ℚ) (1817530162898,1817530162922) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw90,pw233,![pw431,pw432,pw433,pw434]⟩

private def pw435 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw435.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw435 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101110101 : CornerCheck form profiles criticalQ box_10101110101 :=
  cornerCheck_leaf box_10101110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt108 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1010111010 : CornerCheck form profiles criticalQ box_1010111010 :=
  cornerCheck_split box_1010111010 true check_10101110100 check_10101110101

private def box_1010111011 : RayRectangle := box_101011101.half false true

private def box_10101110110 : RayRectangle := box_1010111011.half true false

private def pw436 := cornerPower qLo qHi (81197907/134217728:ℚ) (4508770017623,4508770017650) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (94962861/134217728:ℚ) (5778960523869,5778960523894) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (39254867/134217728:ℚ) (1424828425594,1424828425615) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (53019821/134217728:ℚ) (2294410383051,2294410383076) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw24,pw422,![pw436,pw437,pw438,pw439]⟩

private theorem check_10101110110 : CornerCheck form profiles criticalQ box_10101110110 :=
  cornerCheck_leaf box_10101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt110 pt105 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_10101110111 : RayRectangle := box_1010111011.half true true

private def pw440 := cornerPower qLo qHi (42887397/67108864:ℚ) (4918172147450,4918172147476) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (49387291/67108864:ℚ) (6150904326679,6150904326702) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (17721573/67108864:ℚ) (1211857788996,1211857789016) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (24221467/67108864:ℚ) (1988511822838,1988511822863) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw24,pw233,![pw440,pw441,pw442,pw443]⟩

private theorem check_10101110111 : CornerCheck form profiles criticalQ box_10101110111 :=
  cornerCheck_leaf box_10101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1010111011 : CornerCheck form profiles criticalQ box_1010111011 :=
  cornerCheck_split box_1010111011 true check_10101110110 check_10101110111

private theorem check_101011101 : CornerCheck form profiles criticalQ box_101011101 :=
  cornerCheck_split box_101011101 false check_1010111010 check_1010111011

private theorem check_10101110 : CornerCheck form profiles criticalQ box_10101110 :=
  cornerCheck_split box_10101110 false check_101011100 check_101011101

private def box_10101111 : RayRectangle := box_1010111.half true true

private def box_101011110 : RayRectangle := box_10101111.half false false

private def pw444 := cornerPower qLo qHi (91882899/134217728:ℚ) (5484720353768,5484720353793) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (109443693/134217728:ℚ) (7236723514348,7236723514367) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33162643/134217728:ℚ) (1090618810036,1090618810055) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (33946221/134217728:ℚ) (1131743859063,1131743859083) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw54,pw3,![pw444,pw445,pw446,pw447]⟩

private theorem check_101011110 : CornerCheck form profiles criticalQ box_101011110 :=
  cornerCheck_leaf box_101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt108 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_101011111 : RayRectangle := box_10101111.half false true

private def box_1010111110 : RayRectangle := box_101011111.half false false

private def box_10101111100 : RayRectangle := box_1010111110.half true false

private def pw448 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (21826503/33554432:ℚ) (5058052329454,5058052329480) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (26407993/33554432:ℚ) (6841336074339,6841336074360) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (9243591/33554432:ℚ) (1295880518186,1295880518207) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (9630777/33554432:ℚ) (1382961063327,1382961063348) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw54,pw448,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (177657693/268435456:ℚ) (5198597376295,5198597376321) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (208218275/268435456:ℚ) (6685675559698,6685675559719) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (68605789/268435456:ℚ) (1150648881911,1150648881931) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (82389155/268435456:ℚ) (1538020257169,1538020257192) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw90,pw448,![pw453,pw454,pw455,pw456]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw242.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw242 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101111100 : CornerCheck form profiles criticalQ box_10101111100 :=
  cornerCheck_leaf box_10101111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt115 pt111 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_10101111101 : RayRectangle := box_1010111110.half true true

private def pw457 := cornerPower qLo qHi (186811467/268435456:ℚ) (5629493119389,5629493119414) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (215841717/268435456:ℚ) (7077777931938,7077777931958) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (60982347/268435456:ℚ) (954688040287,954688040305) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (73235381/268435456:ℚ) (1276123319022,1276123319043) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw90,pw3,![pw457,pw458,pw459,pw460]⟩

private def pw461 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw461.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw461 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101111101 : CornerCheck form profiles criticalQ box_10101111101 :=
  cornerCheck_leaf box_10101111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt114 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1010111110 : CornerCheck form profiles criticalQ box_1010111110 :=
  cornerCheck_split box_1010111110 true check_10101111100 check_10101111101

private def box_1010111111 : RayRectangle := box_101011111.half false true

private def box_10101111110 : RayRectangle := box_1010111111.half true false

private def pw462 := cornerPower qLo qHi (90351681/134217728:ℚ) (5340558989149,5340558989175) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (102586303/134217728:ℚ) (6531341292563,6531341292585) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (31631425/134217728:ℚ) (1011889533909,1011889533928) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (43866047/134217728:ℚ) (1699077622665,1699077622688) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw24,pw448,![pw462,pw463,pw464,pw465]⟩

private theorem check_10101111110 : CornerCheck form profiles criticalQ box_10101111110 :=
  cornerCheck_leaf box_10101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt116 pt113 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_10101111111 : RayRectangle := box_1010111111.half true true

private def pw466 := cornerPower qLo qHi (11866071/16777216:ℚ) (5775653216693,5775653216718) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (13299753/16777216:ℚ) (6920138950010,6920138950030) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (3477463/16777216:ℚ) (825554377989,825554378006) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (4911145/16777216:ℚ) (1426801777189,1426801777211) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw466,pw467,pw468,pw469]⟩

private theorem check_10101111111 : CornerCheck form profiles criticalQ box_10101111111 :=
  cornerCheck_leaf box_10101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1010111111 : CornerCheck form profiles criticalQ box_1010111111 :=
  cornerCheck_split box_1010111111 true check_10101111110 check_10101111111

private theorem check_101011111 : CornerCheck form profiles criticalQ box_101011111 :=
  cornerCheck_split box_101011111 false check_1010111110 check_1010111111

private theorem check_10101111 : CornerCheck form profiles criticalQ box_10101111 :=
  cornerCheck_split box_10101111 false check_101011110 check_101011111

private theorem check_1010111 : CornerCheck form profiles criticalQ box_1010111 :=
  cornerCheck_split box_1010111 true check_10101110 check_10101111

private theorem check_101011 : CornerCheck form profiles criticalQ box_101011 :=
  cornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw470 := cornerPower qLo qHi (29840247/33554432:ℚ) (8303289075072,8303289075086) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (37268617/33554432:ℚ) (11810378220744,11810378220761) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (4674423/33554432:ℚ) (439781967804,439781967816) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw470,pw471,pw472,pw472]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt60 pt71 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw473 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (98685/131072:ℚ) (6377338282135,6377338282157) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (130691/131072:ℚ) (9953967506048,9953967506052) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (33149/131072:ℚ) (1131656935914,1131656935934) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (381/131072:ℚ) (954130926,954130929) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw13,pw473,![pw474,pw475,pw476,pw477]⟩

private def pw478 := cornerPower qLo qHi (53572389/67108864:ℚ) (6997276801118,6997276801138) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (63868123/67108864:ℚ) (9245492854235,9245492854243) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (11629349/67108864:ℚ) (621566700031,621566700046) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (5147867/67108864:ℚ) (170814602668,170814602675) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw22,pw473,![pw478,pw479,pw480,pw481]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt121 pt107 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw482 := cornerPower qLo qHi (110190447/134217728:ℚ) (7315140981878,7315140981896) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (124690577/134217728:ℚ) (8898541814023,8898541814033) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (17915759/134217728:ℚ) (410990650258,410990650270) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (15638673/134217728:ℚ) (331331849555,331331849566) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw54,pw473,![pw482,pw483,pw484,pw485]⟩

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt122 pt114 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def pw486 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (101036673/134217728:ℚ) (6375661249047,6375661249070) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (117067135/134217728:ℚ) (8051800783992,8051800784007) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (25539201/134217728:ℚ) (720894874697,720894874713) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (24792447/134217728:ℚ) (687772931823,687772931838) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw54,pw486,![pw487,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (52041171/67108864:ℚ) (6682948437425,6682948437446) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (57010733/67108864:ℚ) (7722319836773,7722319836789) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (10098131/67108864:ℚ) (496943150386,496943150399) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (15067693/67108864:ℚ) (937092204453,937092204471) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw24,pw486,![pw491,pw492,pw493,pw494]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt124 pt119 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw495 := cornerPower qLo qHi (28309029/33554432:ℚ) (7638186757767,7638186757783) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (30411227/33554432:ℚ) (8556513171327,8556513171339) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (3143205/33554432:ℚ) (234455662019,234455662028) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (5245403/33554432:ℚ) (527917597247,527917597261) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw24,pw473,![pw495,pw496,pw497,pw498]⟩

private def pw499 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap42Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw499.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw499 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt123 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw500 := cornerPower qLo qHi (62726163/67108864:ℚ) (8984857702945,8984857702954) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (71491565/67108864:ℚ) (11054693680499,11054693680510) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (4005907/67108864:ℚ) (114783813144,114783813150) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw500,pw501,pw502,pw502]⟩

private def pw503 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw503.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw503 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt120 pt122 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw504 := cornerPower qLo qHi (8221479/8388608:ℚ) (9686067906393,9686067906398) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (8555737/8388608:ℚ) (10317612360236,10317612360241) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (167129/8388608:ℚ) (20162872642,20162872646) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw504,pw505,pw506,pw506]⟩

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_leaf box_1011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt127 pt126 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def pw507 := cornerPower qLo qHi (245453331/536870912:ℚ) (2892475904015,2892475904042) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (308194797/536870912:ℚ) (4149095135107,4149095135134) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (220287507/536870912:ℚ) (2436742835663,2436742835689) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (299806189/536870912:ℚ) (3971532117779,3971532117807) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw111,pw90,![pw507,pw508,pw509,pw510]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt90 pt44 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pw511 := cornerPower qLo qHi (31062375/67108864:ℚ) (2949567623261,2949567623288) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (38143641/67108864:ℚ) (4084295738413,4084295738441) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (26868071/67108864:ℚ) (2343735609938,2343735609964) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw90,pw90,![pw511,pw512,pw513,pw512]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt129 pt45 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw514 := cornerPower qLo qHi (128826387/268435456:ℚ) (3123621469893,3123621469920) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (156386285/268435456:ℚ) (4247197650977,4247197651005) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (103660563/268435456:ℚ) (2213358617759,2213358617785) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (147997677/268435456:ℚ) (3891817831543,3891817831571) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw90,pw54,![pw514,pw515,pw516,pw517]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt91 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pw518 := cornerPower qLo qHi (127295169/268435456:ℚ) (3064981373669,3064981373696) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (149528895/268435456:ℚ) (3955830212063,3955830212091) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (102129345/268435456:ℚ) (2161763336001,2161763336027) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (157917503/268435456:ℚ) (4313297442446,4313297442473) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw54,pw90,![pw518,pw519,pw520,pw521]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt130 pt46 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw522 := cornerPower qLo qHi (16484007/33554432:ℚ) (3241473831986,3241473832014) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (19167577/33554432:ℚ) (4116845599412,4116845599440) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (12289703/33554432:ℚ) (2035288031176,2035288031201) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw54,pw54,![pw522,pw523,pw524,pw523]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def box_110000000100 : RayRectangle := box_11000000010.half true false

private def pw525 := cornerPower qLo qHi (66701637/134217728:ℚ) (3301330952815,3301330952843) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (80099003/134217728:ℚ) (4412438977100,4412438977127) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (49924421/134217728:ℚ) (2085756495543,2085756495567) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (71710395/134217728:ℚ) (3702790968200,3702790968228) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw90,pw292,![pw525,pw526,pw527,pw528]⟩

private theorem check_110000000100 : CornerCheck form profiles criticalQ box_110000000100 :=
  cornerCheck_leaf box_110000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt96 pt131 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_110000000101 : RayRectangle := box_11000000010.half true true

private def pw529 := cornerPower qLo qHi (137980161/268435456:ℚ) (3482643470992,3482643471020) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (164009727/268435456:ℚ) (4579996448319,4579996448346) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (96037121/268435456:ℚ) (1960972741680,1960972741705) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (138843903/268435456:ℚ) (3517260447801,3517260447829) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw90,pw22,![pw529,pw530,pw531,pw532]⟩

private theorem check_110000000101 : CornerCheck form profiles criticalQ box_110000000101 :=
  cornerCheck_leaf box_110000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_split box_11000000010 true check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def pw533 := cornerPower qLo qHi (70512915/134217728:ℚ) (3605268865921,3605268865948) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (80482029/134217728:ℚ) (4445928228191,4445928228218) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (45347091/134217728:ℚ) (1790893902971,1790893902994) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (72093421/134217728:ℚ) (3734186783481,3734186783509) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw54,pw22,![pw533,pw534,pw535,pw536]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt135 pt133 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw537 := cornerPower qLo qHi (68981697/134217728:ℚ) (3481972735498,3481972735526) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (73624639/134217728:ℚ) (3860671526333,3860671526361) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (43815873/134217728:ℚ) (1695998428315,1695998428338) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (82013247/134217728:ℚ) (4580738583256,4580738583283) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw22,pw54,![pw537,pw538,pw539,pw540]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt133 pt47 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw541 := cornerPower qLo qHi (9194823/16777216:ℚ) (3855183068016,3855183068044) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (9679545/16777216:ℚ) (4182230906986,4182230907013) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (5000519/16777216:ℚ) (1468174183355,1468174183377) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw541,pw542,pw543,pw542]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt136 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def box_110000010000 : RayRectangle := box_11000001000.half false false

private def pw544 := cornerPower qLo qHi (272914653/536870912:ℚ) (3421919838917,3421919838945) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (331065123/536870912:ℚ) (4647580393743,4647580393770) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (197417181/536870912:ℚ) (2048130768107,2048130768132) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (272344867/536870912:ℚ) (3410603436324,3410603436352) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw111,pw22,![pw544,pw545,pw546,pw547]⟩

private def pw548 := cornerPower qLo qHi (291222201/536870912:ℚ) (3792818069834,3792818069862) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (346312007/536870912:ℚ) (4991366441835,4991366441861) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (182170297/536870912:ℚ) (1803145589339,1803145589363) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (254037319/536870912:ℚ) (3054435832365,3054435832393) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw111,pw274,![pw548,pw549,pw550,pw551]⟩

private theorem check_110000010000 : CornerCheck form profiles criticalQ box_110000010000 :=
  cornerCheck_leaf box_110000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt103 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110000010001 : RayRectangle := box_11000001000.half false true

private def pw552 := cornerPower qLo qHi (147133935/268435456:ℚ) (3855879486809,3855879486836) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (171633169/268435456:ℚ) (4921970563038,4921970563065) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (88413679/268435456:ℚ) (1720046655471,1720046655495) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (129690129/268435456:ℚ) (3156880274221,3156880274249) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw90,pw274,![pw552,pw553,pw554,pw555]⟩

private theorem check_110000010001 : CornerCheck form profiles criticalQ box_110000010001 :=
  cornerCheck_leaf box_110000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt140 pt135 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_split box_11000001000 false check_110000010000 check_110000010001

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw556 := cornerPower qLo qHi (37544901/67108864:ℚ) (3983149565089,3983149565117) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (42146875/67108864:ℚ) (4784257871600,4784257871626) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (20767685/67108864:ℚ) (1558235519740,1558235519763) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (33758267/67108864:ℚ) (3365484512526,3365484512554) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw54,pw274,![pw556,pw557,pw558,pw559]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt141 pt136 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def pw560 := cornerPower qLo qHi (79666689/134217728:ℚ) (4374752697702,4374752697729) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (88105471/134217728:ℚ) (5131658543733,5131658543759) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (37723649/134217728:ℚ) (1337749237411,1337749237432) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (62939647/134217728:ℚ) (3011124333509,3011124333536) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw54,pw13,![pw560,pw561,pw562,pw563]⟩

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_leaf box_1100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt105 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private def pw564 := cornerPower qLo qHi (78135471/134217728:ℚ) (4242233781677,4242233781705) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (81248081/134217728:ℚ) (4513186631597,4513186631624) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (36192431/134217728:ℚ) (1252713684664,1252713684684) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (72859473/134217728:ℚ) (3797271376529,3797271376557) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw22,pw274,![pw564,pw565,pw566,pw567]⟩

private theorem check_1100000110 : CornerCheck form profiles criticalQ box_1100000110 :=
  cornerCheck_leaf box_1100000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt142 pt138 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1100000111 : RayRectangle := box_110000011.half true true

private def pw568 := cornerPower qLo qHi (41356179/67108864:ℚ) (4642782156431,4642782156458) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (42529901/67108864:ℚ) (4853353066099,4853353066125) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (16190355/67108864:ℚ) (1050142860587,1050142860606) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (34141293/67108864:ℚ) (3426207242435,3426207242463) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw568,pw569,pw570,pw571]⟩

private theorem check_1100000111 : CornerCheck form profiles criticalQ box_1100000111 :=
  cornerCheck_leaf box_1100000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_split box_110000011 true check_1100000110 check_1100000111

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pw572 := cornerPower qLo qHi (75073035/134217728:ℚ) (3981739978868,3981739978896) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (67533301/134217728:ℚ) (3366809291283,3366809291310) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (33129995/134217728:ℚ) (1088917535763,1088917535782) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (92699125/134217728:ℚ) (5562144203374,5562144203399) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw13,pw54,![pw572,pw573,pw574,pw575]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt137 pt49 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pw576 := cornerPower qLo qHi (39824961/67108864:ℚ) (4373293465650,4373293465678) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (35672511/67108864:ℚ) (3672933403234,3672933403261) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (14659137/67108864:ℚ) (897140521719,897140521737) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (44061119/67108864:ℚ) (5133206481163,5133206481189) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw576,pw577,pw578,pw579]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt138 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw580 := cornerPower qLo qHi (5550231/8388608:ℚ) (5196264660617,5196264660643) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (4935529/8388608:ℚ) (4314138401368,4314138401396) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (1355927/8388608:ℚ) (556641698217,556641698231) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw580,pw581,pw582,pw581]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt145 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def box_110001000 : RayRectangle := box_11000100.half false false

private def box_1100010000 : RayRectangle := box_110001000.half false false

private def box_11000100000 : RayRectangle := box_1100010000.half true false

private def pw583 := cornerPower qLo qHi (156287709/268435456:ℚ) (4242955228545,4242955228572) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (179256611/268435456:ℚ) (5272948517203,5272948517229) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (80790237/268435456:ℚ) (1490981228801,1490981228824) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (120536355/268435456:ℚ) (2811084806554,2811084806581) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw90,pw13,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (165441483/268435456:ℚ) (4643528029865,4643528029892) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (186880053/268435456:ℚ) (5632769292630,5632769292655) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (73166795/268435456:ℚ) (1274229636480,1274229636500) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (111382581/268435456:ℚ) (2480324496563,2480324496589) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw90,pw422,![pw587,pw588,pw589,pw590]⟩

private theorem check_11000100000 : CornerCheck form profiles criticalQ box_11000100000 :=
  cornerCheck_leaf box_11000100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt112 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11000100001 : RayRectangle := box_1100010000.half true true

private def pw591 := cornerPower qLo qHi (174595257/268435456:ℚ) (5057282541111,5057282541138) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (194503495/268435456:ℚ) (6001281286592,6001281286615) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (65543353/268435456:ℚ) (1070310217949,1070310217968) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (102228807/268435456:ℚ) (2165101114025,2165101114050) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw90,pw233,![pw591,pw592,pw593,pw594]⟩

private theorem check_11000100001 : CornerCheck form profiles criticalQ box_11000100001 :=
  cornerCheck_leaf box_11000100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt113 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1100010000 : CornerCheck form profiles criticalQ box_1100010000 :=
  cornerCheck_split box_1100010000 true check_11000100000 check_11000100001

private def box_1100010001 : RayRectangle := box_110001000.half false true

private def pw595 := cornerPower qLo qHi (88820463/134217728:ℚ) (5197819761469,5197819761495) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (95728913/134217728:ℚ) (5853022536831,5853022536855) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (30100207/134217728:ℚ) (935358960410,935358960428) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (53785873/134217728:ℚ) (2347174401433,2347174401459) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw54,pw233,![pw595,pw596,pw597,pw598]⟩

private theorem check_1100010001 : CornerCheck form profiles criticalQ box_1100010001 :=
  cornerCheck_leaf box_1100010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt151 pt143 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_split box_110001000 false check_1100010000 check_1100010001

private def box_110001001 : RayRectangle := box_11000100.half false true

private def pw599 := cornerPower qLo qHi (22966533/33554432:ℚ) (5483134106177,5483134106202) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (23170811/33554432:ℚ) (5560633978273,5560633978298) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (6189317/33554432:ℚ) (686226795237,686226795253) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (14782203/33554432:ℚ) (2727321548079,2727321548106) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw22,pw233,![pw599,pw600,pw601,pw602]⟩

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_leaf box_110001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt152 pt145 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def box_110001010 : RayRectangle := box_11000101.half false false

private def box_1100010100 : RayRectangle := box_110001010.half false false

private def box_11000101000 : RayRectangle := box_1100010100.half true false

private def pw603 := cornerPower qLo qHi (183749031/268435456:ℚ) (5483927208805,5483927208830) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (202126937/268435456:ℚ) (6378341409154,6378341409176) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (57919911/268435456:ℚ) (879824328004,879824328021) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (93075033/268435456:ℚ) (1865978616472,1865978616496) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw90,pw448,![pw603,pw604,pw605,pw606]⟩

private theorem check_11000101000 : CornerCheck form profiles criticalQ box_11000101000 :=
  cornerCheck_leaf box_11000101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt118 pt151 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11000101001 : RayRectangle := box_1100010100.half true true

private def pw607 := cornerPower qLo qHi (192902805/268435456:ℚ) (5923191364560,5923191364584) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (209750379/268435456:ℚ) (6763814298251,6763814298272) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (50296469/268435456:ℚ) (703482014456,703482014471) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (83921259/268435456:ℚ) (1583597594732,1583597594755) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw90,pw3,![pw607,pw608,pw609,pw610]⟩

private theorem check_11000101001 : CornerCheck form profiles criticalQ box_11000101001 :=
  cornerCheck_leaf box_11000101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt119 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1100010100 : CornerCheck form profiles criticalQ box_1100010100 :=
  cornerCheck_split box_1100010100 true check_11000101000 check_11000101001

private def box_1100010101 : RayRectangle := box_110001010.half false true

private def pw611 := cornerPower qLo qHi (97974237/134217728:ℚ) (6072098490212,6072098490236) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (103352355/134217728:ℚ) (6608811864514,6608811864535) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (22476765/134217728:ℚ) (588773857921,588773857935) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (44632099/134217728:ℚ) (1746345845655,1746345845679) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw54,pw3,![pw611,pw612,pw613,pw614]⟩

private theorem check_1100010101 : CornerCheck form profiles criticalQ box_1100010101 :=
  cornerCheck_leaf box_1100010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt155 pt152 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110001010 : CornerCheck form profiles criticalQ box_110001010 :=
  cornerCheck_split box_110001010 false check_1100010100 check_1100010101

private def box_110001011 : RayRectangle := box_11000101.half false true

private def pw615 := cornerPower qLo qHi (50509953/67108864:ℚ) (6373984378748,6373984378771) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (50153343/67108864:ℚ) (6302806027269,6302806027292) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (8566913/67108864:ℚ) (382925251654,382925251665) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (24987519/67108864:ℚ) (2089109195655,2089109195680) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw615,pw616,pw617,pw618]⟩

private theorem check_110001011 : CornerCheck form profiles criticalQ box_110001011 :=
  cornerCheck_leaf box_110001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt156 pt153 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_split box_11000101 false check_110001010 check_110001011

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw619 := cornerPower qLo qHi (26777811/33554432:ℚ) (6993806056672,6993806056691) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (23553837/33554432:ℚ) (5707026964064,5707026964088) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (1611987/33554432:ℚ) (81358679951,81358679957) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (15165229/33554432:ℚ) (2840174193867,2840174193894) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw619,pw620,pw621,pw622]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt157 pt148 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def pw623 := cornerPower qLo qHi (25246593/33554432:ℚ) (6370631126562,6370631126584) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (16696447/33554432:ℚ) (3307934709132,3307934709159) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (80769/33554432:ℚ) (707566840,707566843) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (25085055/33554432:ℚ) (6306146061153,6306146061176) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw623,pw624,pw625,pw626]⟩

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_leaf box_110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt148 pt51 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110011 : RayRectangle := box_11001.half true true

private def pw627 := cornerPower qLo qHi (3727935/4194304:ℚ) (8295895564206,8295895564219) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (2563521/4194304:ℚ) (4582458318549,4582458318576) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (466369/4194304:ℚ) (307649601829,307649601839) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw627,pw628,pw629,pw628]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt158 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def box_11010000 : RayRectangle := box_1101000.half false false

private def box_110100000 : RayRectangle := box_11010000.half true false

private def pw630 := cornerPower qLo qHi (107128011/134217728:ℚ) (6995541349454,6995541349474) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (110975797/134217728:ℚ) (7397947492335,7397947492353) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (14853323/134217728:ℚ) (305349793388,305349793398) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (35478325/134217728:ℚ) (1213764776807,1213764776827) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw54,pw486,![pw630,pw631,pw632,pw633]⟩

private theorem check_110100000 : CornerCheck form profiles criticalQ box_110100000 :=
  cornerCheck_leaf box_110100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt125 pt156 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_110100001 : RayRectangle := box_11010000.half true true

private def pw634 := cornerPower qLo qHi (116281785/134217728:ℚ) (7966355814300,7966355814315) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (118599239/134217728:ℚ) (8219457714655,8219457714668) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (7229881/134217728:ℚ) (97542028141,97542028147) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (26324551/134217728:ℚ) (756345114050,756345114066) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw54,pw473,![pw634,pw635,pw636,pw637]⟩

private theorem check_110100001 : CornerCheck form profiles criticalQ box_110100001 :=
  cornerCheck_leaf box_110100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt126 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_split box_11010000 true check_110100000 check_110100001

private def box_11010001 : RayRectangle := box_1101000.half false true

private def pw638 := cornerPower qLo qHi (59663727/67108864:ℚ) (8299592015786,8299592015799) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (57776785/67108864:ℚ) (7887428064949,7887428064964) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (943471/67108864:ℚ) (11602941157,11602941160) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (15833745/67108864:ℚ) (1013718745963,1013718745982) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw22,pw473,![pw638,pw639,pw640,pw641]⟩

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_leaf box_11010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt162 pt157 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw642 := cornerPower qLo qHi (15677349/16777216:ℚ) (8981051404123,8981051404132) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (13682779/16777216:ℚ) (7238666537847,7238666537865) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (1099867/16777216:ℚ) (133164208838,133164208845) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (5294171/16777216:ℚ) (1607154110166,1607154110189) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw13,pw473,![pw642,pw643,pw644,pw645]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt163 pt158 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw646 := cornerPower qLo qHi (68817501/67108864:ℚ) (10406536751691,10406536751697) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (65400227/67108864:ℚ) (9599473610403,9599473610408) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (6679971/67108864:ℚ) (258142289648,258142289657) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw646,pw647,pw648,pw648]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt128 pt163 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw649 := cornerPower qLo qHi (35931585/33554432:ℚ) (11145905627382,11145905627394) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (31177279/33554432:ℚ) (8900638866951,8900638866961) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (6011455/33554432:ℚ) (655235006422,655235006437) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw649,pw650,pw651,pw651]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt165 pt164 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def pw652 := cornerPower qLo qHi (19488627/16777216:ℚ) (12680015844870,12680015844893) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (14065805/16777216:ℚ) (7562453452184,7562453452201) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (5677197/16777216:ℚ) (1795307914582,1795307914606) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw652,pw653,pw654,pw654]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt166 pt160 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw655 := cornerPower qLo qHi (31337931/33554432:ℚ) (8973440592378,8973440592388) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (10605109/33554432:ℚ) (1611189680989,1611189681012) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (35770933/33554432:ℚ) (11067024072228,11067024072239) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw655,pw656,pw656,pw657]⟩

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_leaf box_11100 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt159 pt54 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half true true

private def pw658 := cornerPower qLo qHi (17957409/16777216:ℚ) (11137663220283,11137663220294) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (7208415/16777216:ℚ) (2621252011285,2621252011312) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (15597023/16777216:ℚ) (8908226837363,8908226837373) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw658,pw659,pw659,pw660]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt160 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def pw661 := cornerPower qLo qHi (2816787/2097152:ℚ) (15961433468351,15961433468404) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (1377517/2097152:ℚ) (5136793793766,5136793793792) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw661,pw662,pw662,pw662]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt167 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(7/20:ℚ), (27/80:ℚ), (3/16:ℚ), (1/8:ℚ)], ![(7/20:ℚ), (21/80:ℚ), (21/80:ℚ), (1/8:ℚ)], ![(7/20:ℚ), (21/80:ℚ), (3/16:ℚ), (1/5:ℚ)], ![(11/40:ℚ), (27/80:ℚ), (21/80:ℚ), (1/8:ℚ)], ![(11/40:ℚ), (27/80:ℚ), (3/16:ℚ), (1/5:ℚ)], ![(11/40:ℚ), (21/80:ℚ), (21/80:ℚ), (1/5:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(292143257/1000000000:ℚ), (44136353/125000000:ℚ), (354765919/1000000000:ℚ)], ![(327922867/1000000000:ℚ), (327922867/1000000000:ℚ), (172077133/500000000:ℚ)], ![(320111897/1000000000:ℚ), (335847377/1000000000:ℚ), (172020363/500000000:ℚ)], ![(163156769/500000000:ℚ), (170565973/500000000:ℚ), (83138629/250000000:ℚ)], ![(39578947/125000000:ℚ), (346081941/1000000000:ℚ), (337286483/1000000000:ℚ)], ![(335014151/1000000000:ℚ), (66343351/200000000:ℚ), (166634547/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCentralCornerChart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHigherCornerChart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1659925/4194304:ℚ), (1289305/4194304:ℚ), (351913/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(23/50:ℚ), (13/50:ℚ), (4/25:ℚ), (3/25:ℚ)] ![(67563823/250000000:ℚ), (69696627/200000000:ℚ), (381261573/1000000000:ℚ)],
  cornerProfileOf 1 ![(23/50:ℚ), (9/50:ℚ), (6/25:ℚ), (3/25:ℚ)] ![(331332509/1000000000:ℚ), (289037063/1000000000:ℚ), (94907607/250000000:ℚ)],
  cornerProfileOf 1 ![(23/50:ℚ), (9/50:ℚ), (4/25:ℚ), (1/5:ℚ)] ![(328487623/1000000000:ℚ), (345879547/1000000000:ℚ), (32563283/100000000:ℚ)],
  cornerProfileOf 1 ![(19/50:ℚ), (13/50:ℚ), (6/25:ℚ), (3/25:ℚ)] ![(313592571/1000000000:ℚ), (162419981/500000000:ℚ), (361567467/1000000000:ℚ)],
  cornerProfileOf 1 ![(19/50:ℚ), (13/50:ℚ), (4/25:ℚ), (1/5:ℚ)] ![(39761161/125000000:ℚ), (86642919/250000000:ℚ), (83834759/250000000:ℚ)],
  cornerProfileOf 1 ![(19/50:ℚ), (9/50:ℚ), (6/25:ℚ), (1/5:ℚ)] ![(340913947/1000000000:ℚ), (326803641/1000000000:ℚ), (83070603/250000000:ℚ)]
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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3471771/8388608:ℚ) (2470240986215,2470240986241) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (13305445/8388608:ℚ) (20774501002911,20774501003016) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (3101151/16777216:ℚ) (688510038697,688510038713) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (11489759/16777216:ℚ) (5488048457262,5488048457287) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (22064673/16777216:ℚ) (15437431155054,15437431155102) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (4409163/16777216:ℚ) (1202666552068,1202666552088) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (20756661/16777216:ℚ) (14012322495632,14012322495667) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (12797771/16777216:ℚ) (6510754126894,6510754126915) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (141693/4194304:ℚ) (46561442998,46561443003) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2238845/4194304:ℚ) (3697280143796,3697280143824) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (4052611/4194304:ℚ) (9469879598034,9469879598040) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (58587/524288:ℚ) (310086149735,310086149745) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (465701/524288:ℚ) (8287689573572,8287689573586) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (582875/524288:ℚ) (11828155067829,11828155067845) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw16,pw17,pw18]⟩

private def pw19 := cornerPower qLo qHi (1967607/16777216:ℚ) (334769718801,334769718812) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (6421001/16777216:ℚ) (2182151733845,2182151733870) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (10356215/16777216:ℚ) (4655008718349,4655008718376) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (14809609/16777216:ℚ) (8206020369562,8206020369576) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw23 := cornerPower qLo qHi (92655/2097152:ℚ) (71245024574,71245024579) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (2004497/2097152:ℚ) (9308847294347,9308847294354) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (2189807/2097152:ℚ) (10709252199509,10709252199516) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (3275619/16777216:ℚ) (750906005472,750906005488) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (13501597/16777216:ℚ) (7087334828753,7087334828773) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (11664227/16777216:ℚ) (5620715274171,5620715274196) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5112989/16777216:ℚ) (1520855549456,1520855549478) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw30 := cornerPower qLo qHi (2708847/33554432:ℚ) (185221246171,185221246179) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (22456977/33554432:ℚ) (5291572648075,5291572648100) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (27874671/33554432:ℚ) (7453270719249,7453270719267) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (14068369/33554432:ℚ) (2521546162208,2521546162235) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (7777605/33554432:ℚ) (985600589765,985600589783) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (17388219/33554432:ℚ) (3527779752944,3527779752971) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (16166213/33554432:ℚ) (3142986130221,3142986130249) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (25776827/33554432:ℚ) (6583993679362,6583993679383) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw40 := cornerPower qLo qHi (2621613/16777216:ℚ) (527570371458,527570371471) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (9961299/16777216:ℚ) (4376815876362,4376815876390) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (11010221/16777216:ℚ) (5129470565454,5129470565480) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw40,pw41,pw42,pw41]⟩

private def pw43 := cornerPower qLo qHi (9085617/33554432:ℚ) (1260954636730,1260954636750) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (24468815/33554432:ℚ) (6062378813165,6062378813188) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (17474225/33554432:ℚ) (3555476036998,3555476037026) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (16080207/33554432:ℚ) (3116525199985,3116525200012) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw47 := cornerPower qLo qHi (14328843/67108864:ℚ) (865313852717,865313852734) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (44391413/67108864:ℚ) (5194329255844,5194329255869) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (39494667/67108864:ℚ) (4315945639539,4315945639567) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (36002805/67108864:ℚ) (3726980463404,3726980463432) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (19397601/67108864:ℚ) (1398474998561,1398474998582) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (39322655/67108864:ℚ) (4286190545062,4286190545089) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (27786209/67108864:ℚ) (2471938584293,2471938584319) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (47711263/67108864:ℚ) (5823359235881,5823359235906) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw57 := cornerPower qLo qHi (8431611/33554432:ℚ) (1120152508401,1120152508421) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (20928517/33554432:ℚ) (4732216016460,4732216016486) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (16820219/33554432:ℚ) (3346885288003,3346885288030) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw57,pw58,pw59,pw58]⟩

private def pw60 := cornerPower qLo qHi (20705613/67108864:ℚ) (1550860218506,1550860218528) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (46403251/67108864:ℚ) (5572359334695,5572359334720) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (29094221/67108864:ℚ) (2658894847198,2658894847225) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (38014643/67108864:ℚ) (4062424820511,4062424820539) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw64 := cornerPower qLo qHi (37568835/134217728:ℚ) (1329058265608,1329058265629) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (88260285/134217728:ℚ) (5145957593688,5145957593714) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (62734659/134217728:ℚ) (2995595539446,2995595539474) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (79871677/134217728:ℚ) (4392607324192,4392607324219) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (42637593/134217728:ℚ) (1624281912439,1624281912462) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (83191527/134217728:ℚ) (4685484358225,4685484358252) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (51026201/134217728:ℚ) (2159182561916,2159182561942) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (91580135/134217728:ℚ) (5456103355407,5456103355432) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw73.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt13 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def pw74 := cornerPower qLo qHi (2904999/8388608:ℚ) (1862323690305,1862323690329) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5483609/8388608:ℚ) (5097753165332,5097753165358) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw74,pw75,pw74,pw75]⟩

private def gap7Cap : ℚ := pw72.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_leaf box_001111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw76 := cornerPower qLo qHi (659595/16777216:ℚ) (59214255798,59214255803) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (9048203/16777216:ℚ) (3758203758772,3758203758800) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (24506229/16777216:ℚ) (18231232385092,18231232385169) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw76,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (2250993/8388608:ℚ) (1243042423898,1243042423919) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1943311/8388608:ℚ) (984724822082,984724822100) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (10331919/8388608:ℚ) (13913134650001,13913134650035) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw79,pw80,pw79,pw81]⟩

private def gap8Cap : ℚ := pw13.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw82 := cornerPower qLo qHi (1596987/8388608:ℚ) (721458261230,721458261246) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (15180229/8388608:ℚ) (25601652050598,25601652050763) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw82,pw82,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (7036365/16777216:ℚ) (2522785151698,2522785151725) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1352243/16777216:ℚ) (184748849515,184748849523) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (26518067/16777216:ℚ) (20659764323598,20659764323702) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw84,pw85,pw85,pw86]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw87 := cornerPower qLo qHi (12846363/33554432:ℚ) (2183326362042,2183326362067) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (12319461/33554432:ℚ) (2043104571646,2043104571671) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (4457755/33554432:ℚ) (407913863163,407913863174) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (37485285/33554432:ℚ) (11919389528041,11919389528058) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw87,pw88,pw89,pw90]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt9 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw91 := cornerPower qLo qHi (644499/2097152:ℚ) (1541178962229,1541178962251) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (928365/2097152:ℚ) (2748299751420,2748299751447) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1976941/2097152:ℚ) (9106837421236,9106837421244) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw91,pw92,pw91,pw93]⟩

private def pw94 := cornerPower qLo qHi (24466359/67108864:ℚ) (2020471465476,2020471465501) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (34253897/67108864:ℚ) (3444134960973,3444134961000) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (16077751/67108864:ℚ) (1038590263603,1038590263622) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (59419721/67108864:ℚ) (8245858436270,8245858436283) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw94,pw95,pw96,pw97]⟩

private def gap10Cap : ℚ := pw38.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw98 := cornerPower qLo qHi (5482995/16777216:ℚ) (1698949501725,1698949501748) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (9197069/16777216:ℚ) (3856675729757,3856675729784) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (13391373/16777216:ℚ) (6995849055275,6995849055295) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw98,pw99,pw98,pw100]⟩

private def pw101 := cornerPower qLo qHi (47706351/134217728:ℚ) (1940803010562,1940803010587) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (78122769/134217728:ℚ) (4241140790105,4241140790132) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (39317743/134217728:ℚ) (1428447323424,1428447323446) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (103288593/134217728:ℚ) (6602350778015,6602350778036) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw101,pw102,pw103,pw104]⟩

private def gap11Cap : ℚ := pw55.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt17 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def pw105 := cornerPower qLo qHi (25774371/67108864:ℚ) (2194333143424,2194333143450) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (41334493/67108864:ℚ) (4638924089763,4638924089790) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (17385763/67108864:ℚ) (1175663342715,1175663342735) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (49723101/67108864:ℚ) (6217324256510,6217324256533) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw105,pw106,pw107,pw108]⟩

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_leaf box_011010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt18 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw109 := cornerPower qLo qHi (14154375/33554432:ℚ) (2546022481635,2546022481661) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (19400057/33554432:ℚ) (4196266955524,4196266955552) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5765767/33554432:ℚ) (613300882318,613300882333) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (27788665/33554432:ℚ) (7416854687494,7416854687512) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw109,pw110,pw111,pw112]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt28 pt25 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw113 := cornerPower qLo qHi (8344377/16777216:ℚ) (3305519309168,3305519309196) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8432839/16777216:ℚ) (3361233278641,3361233278668) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (44231/16777216:ℚ) (817320866,817320869) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (16821447/16777216:ℚ) (10041817732756,10041817732759) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw113,pw114,pw115,pw116]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt29 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw117 := cornerPower qLo qHi (17915121/33554432:ℚ) (3698707079314,3698707079342) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7250703/33554432:ℚ) (881888860220,881888860238) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (49193743/33554432:ℚ) (18338226462706,18338226462784) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw117,pw118,pw118,pw119]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt23 pt22 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw120 := cornerPower qLo qHi (2719689/4194304:ℚ) (5032735534521,5032735534548) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1474615/4194304:ℚ) (1907465673238,1907465673262) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (5668919/4194304:ℚ) (16120445647078,16120445647133) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw120,pw121,pw121,pw122]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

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

private def pw123 := cornerPower qLo qHi (4583631/16777216:ℚ) (1278961255330,1278961255351) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (20582193/16777216:ℚ) (13826106422528,13826106422561) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (12972239/16777216:ℚ) (6651993804737,6651993804759) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw123,pw124,pw125,pw123]⟩

private def pw126 := cornerPower qLo qHi (3559005/8388608:ℚ) (2569338351003,2569338351029) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (9023907/8388608:ℚ) (11226665354553,11226665354565) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (635299/8388608:ℚ) (167383997723,167383997731) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw126,pw127,pw126,pw128]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt33 pt7 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw129 := cornerPower qLo qHi (10393629/33554432:ℚ) (1560563831241,1560563831263) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (31549411/33554432:ℚ) (9069609021470,9069609021479) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (18782237/33554432:ℚ) (3986441249938,3986441249966) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (6383587/33554432:ℚ) (720677769722,720677769737) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (1616001/4194304:ℚ) (2205360339028,2205360339054) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (3626879/4194304:ℚ) (7942300768430,7942300768445) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1529727/4194304:ℚ) (2021685331530,2021685331555) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw133,pw134,pw133,pw135]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt35 pt11 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw136 := cornerPower qLo qHi (22013625/67108864:ℚ) (1708984644958,1708984644981) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (53483847/67108864:ℚ) (6978955921413,6978955921433) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (30402233/67108864:ℚ) (2850834227884,2850834227911) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (28318023/67108864:ℚ) (2547344454062,2547344454089) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (6137001/16777216:ℚ) (2031168304004,2031168304029) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (12737367/16777216:ℚ) (6462115499567,6462115499589) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8543063/16777216:ℚ) (3431132792450,3431132792477) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw140,pw141,pw140,pw142]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt37 pt15 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw143 := cornerPower qLo qHi (45253617/134217728:ℚ) (1785046429524,1785046429548) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (97352719/134217728:ℚ) (6011159905035,6011159905058) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (53642225/134217728:ℚ) (2337246528502,2337246528528) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (72186895/134217728:ℚ) (3741863488547,3741863488574) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (43945605/134217728:ℚ) (1703964346839,1703964346862) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (90272123/134217728:ℚ) (5333107527831,5333107527856) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (52334213/134217728:ℚ) (2247563675040,2247563675065) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (81883515/134217728:ℚ) (4569259252076,4569259252103) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (11946999/33554432:ℚ) (1946070105242,1946070105267) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (23704585/33554432:ℚ) (5765027271905,5765027271929) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (19510281/33554432:ℚ) (4234117819397,4234117819425) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw151,pw152,pw151,pw153]⟩

private def gap14Cap : ℚ := pw72.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def pw154 := cornerPower qLo qHi (91733601/268435456:ℚ) (1823533975833,1823533975857) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (185090463/268435456:ℚ) (5547515868215,5547515868240) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (100122209/268435456:ℚ) (2094814512815,2094814512840) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (159924639/268435456:ℚ) (4400510916880,4400510916908) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (96802359/268435456:ℚ) (1985795943284,1985795943309) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (180021705/268435456:ℚ) (5308663762155,5308663762181) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (88413751/268435456:ℚ) (1720048875570,1720048875594) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (171633097/268435456:ℚ) (4921967290466,4921967290492) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw72,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap15Cap : ℚ := pw162.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_leaf box_10010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt42 pt18 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw163 := cornerPower qLo qHi (50322375/134217728:ℚ) (2112169187182,2112169187207) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (92283961/134217728:ℚ) (5522713395556,5522713395581) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (41933767/134217728:ℚ) (1581991071813,1581991071836) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (83895353/134217728:ℚ) (4748468580248,4748468580275) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw167.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw167 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt41 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw168 := cornerPower qLo qHi (51630387/134217728:ℚ) (2199844191125,2199844191150) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (99364557/134217728:ℚ) (6209235912920,6209235912943) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (43241779/134217728:ℚ) (1660913109487,1660913109511) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (74198733/134217728:ℚ) (3908493770748,3908493770776) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw168,pw169,pw170,pw171]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw73.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw73 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt38 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw172 := cornerPower qLo qHi (27082383/67108864:ℚ) (2373435067210,2373435067236) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (48415089/67108864:ℚ) (5960101561757,5960101561781) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (18693775/67108864:ℚ) (1318907860537,1318907860558) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (40026481/67108864:ℚ) (4408419752126,4408419752153) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw172,pw173,pw174,pw175]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw176 := cornerPower qLo qHi (28390395/67108864:ℚ) (2557670610629,2557670610656) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (55495685/67108864:ℚ) (7399592970301,7399592970319) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (20001787/67108864:ℚ) (1468140561822,1468140561844) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (30329861/67108864:ℚ) (2840085589152,2840085589179) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw176,pw177,pw178,pw179]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt36 pt38 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw180 := cornerPower qLo qHi (59315169/134217728:ℚ) (2740958015328,2740958015355) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (108456991/134217728:ℚ) (7133588032552,7133588032571) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (34149345/134217728:ℚ) (1142496019116,1142496019136) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (66513951/134217728:ℚ) (3286619832893,3286619832920) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw180,pw181,pw182,pw183]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw184 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (27736389/67108864:ℚ) (2464917515510,2464917515536) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (51955387/67108864:ℚ) (6665496773008,6665496773029) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (19347781/67108864:ℚ) (1392786431003,1392786431024) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (35178171/67108864:ℚ) (3592588767557,3592588767585) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw55,pw184,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (58007157/134217728:ℚ) (2645777403566,2645777403592) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (101376395/134217728:ℚ) (6409671947444,6409671947466) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (32841333/134217728:ℚ) (1073918175989,1073918176008) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (76210571/134217728:ℚ) (4077788242411,4077788242439) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw184,![pw189,pw190,pw191,pw192]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt49 pt46 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def pw193 := cornerPower qLo qHi (15462387/33554432:ℚ) (2928885225798,2928885225825) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (26480653/33554432:ℚ) (6871194653442,6871194653463) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (7073779/33554432:ℚ) (848026419551,848026419568) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (18092045/33554432:ℚ) (3756768393427,3756768393455) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw197.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw197 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_leaf box_1001011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt48 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw198 := cornerPower qLo qHi (16770399/33554432:ℚ) (3331186889558,3331186889586) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (33561249/33554432:ℚ) (10003220239691,10003220239694) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (8381791/33554432:ℚ) (1109680318702,1109680318721) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (8395425/33554432:ℚ) (1112542583833,1112542583852) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw198,pw199,pw200,pw201]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt34 pt36 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw202 := cornerPower qLo qHi (36075177/67108864:ℚ) (3738861806489,3738861806517) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (64588119/67108864:ℚ) (9411230958958,9411230958965) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (10909353/67108864:ℚ) (561687645432,561687645446) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (22645079/67108864:ℚ) (1787331492552,1787331492575) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw202,pw203,pw204,pw205]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt52 pt47 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def pw206 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (16116393/33554432:ℚ) (3127648258982,3127648259010) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (30020951/33554432:ℚ) (8383125741449,8383125741462) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (7727785/33554432:ℚ) (975612955181,975612955199) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (13243735/33554432:ℚ) (2291332821068,2291332821094) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw38,pw206,![pw207,pw208,pw209,pw210]⟩

private def pw211 := cornerPower qLo qHi (34767165/67108864:ℚ) (3526288944840,3526288944868) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (57507523/67108864:ℚ) (7829246776336,7829246776352) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (9601341/67108864:ℚ) (458755830982,458755830994) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (32341699/67108864:ℚ) (3144414957888,3144414957915) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw206,![pw211,pw212,pw213,pw214]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_leaf box_10011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw215 := cornerPower qLo qHi (9652389/16777216:ℚ) (4163649388269,4163649388296) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (15513435/16777216:ℚ) (8832677493907,8832677493918) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (1263781/16777216:ℚ) (165962862156,165962862163) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (7124827/16777216:ℚ) (2573239536574,2573239536601) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw219.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw219 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt53 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw220 := cornerPower qLo qHi (4213011/8388608:ℚ) (3356927671269,3356927671297) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (12564205/8388608:ℚ) (18970288072654,18970288072739) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw220,pw221,pw220,pw220]⟩

private def pw222 := cornerPower qLo qHi (10960401/16777216:ℚ) (5092731871412,5092731871439) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (22594031/16777216:ℚ) (16028547328991,16028547329045) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (2571793/16777216:ℚ) (511768537949,511768537962) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw222,pw223,pw224,pw224]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt57 pt34 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw225 := cornerPower qLo qHi (24455181/33554432:ℚ) (6057025759150,6057025759174) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (42653683/33554432:ℚ) (14627281696244,14627281696285) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (710643/33554432:ℚ) (22213490120,22213490124) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw225,pw226,pw227,pw227]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt58 pt52 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw228 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (10306395/16777216:ℚ) (4619565736237,4619565736264) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (19053733/16777216:ℚ) (12234474267458,12234474267477) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (1917787/16777216:ℚ) (321434784906,321434784916) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (2276517/16777216:ℚ) (421818736631,421818736643) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw228,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (23147169/33554432:ℚ) (5551644041544,5551644041569) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (35573087/33554432:ℚ) (10970164356363,10970164356373) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (2018655/33554432:ℚ) (116213245002,116213245009) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (10407263/33554432:ℚ) (1563809641808,1563809641831) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw228,![pw233,pw234,pw235,pw236]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt60 pt56 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def pw237 := cornerPower qLo qHi (3373695/4194304:ℚ) (7081664007585,7081664007605) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (5014913/4194304:ℚ) (13273902861392,13273902861420) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (820609/4194304:ℚ) (753384389930,753384389946) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw237,pw238,pw239,pw239]⟩

private def pw240 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw240.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw240 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_leaf box_101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt59 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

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

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def pw241 := cornerPower qLo qHi (49014363/134217728:ℚ) (2025817279007,2025817279032) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (85203365/134217728:ℚ) (4866342592600,4866342592627) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (40625755/134217728:ℚ) (1504496176944,1504496176966) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (93591973/134217728:ℚ) (5647293925529,5647293925554) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (101871117/268435456:ℚ) (2153106513320,2153106513345) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (174952947/268435456:ℚ) (5073713792651,5073713792677) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (76705293/268435456:ℚ) (1373274467999,1373274468020) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (183341555/268435456:ℚ) (5464665013158,5464665013183) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw55,pw72,![pw245,pw246,pw247,pw248]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt43 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw249 := cornerPower qLo qHi (26428377/67108864:ℚ) (2283235913856,2283235913881) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (44874791/67108864:ℚ) (5284261465466,5284261465492) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (18039769/67108864:ℚ) (1246526066518,1246526066539) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw249,pw250,pw251,pw250]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw252 := cornerPower qLo qHi (55391133/134217728:ℚ) (2459169948686,2459169948712) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (87215203/134217728:ℚ) (5049716383439,5049716383465) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (30225309/134217728:ℚ) (941528025899,941528025917) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (95603811/134217728:ℚ) (5840903886541,5840903886565) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw252,pw253,pw254,pw255]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt65 pt28 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw256 := cornerPower qLo qHi (56699145/134217728:ℚ) (2551844093246,2551844093273) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (94295799/134217728:ℚ) (5714752829602,5714752829627) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (31533321/134217728:ℚ) (1006919884558,1006919884576) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (85907191/134217728:ℚ) (4930209671215,4930209671241) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw256,pw257,pw258,pw259]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt46 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw260 := cornerPower qLo qHi (14808381/33554432:ℚ) (2734980643321,2734980643348) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (22940355/33554432:ℚ) (5473231624412,5473231624437) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (6419773/33554432:ℚ) (727163438988,727163439004) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw260,pw261,pw262,pw261]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt67 pt66 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw263 := cornerPower qLo qHi (60459891/134217728:ℚ) (2825270849569,2825270849596) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (82146445/134217728:ℚ) (4592535659873,4592535659900) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (18516851/134217728:ℚ) (433059428230,433059428242) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (107312269/134217728:ℚ) (7014621508954,7014621508973) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw13,pw55,![pw263,pw264,pw265,pw266]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt66 pt29 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw267 := cornerPower qLo qHi (32151141/67108864:ℚ) (3115101063427,3115101063454) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (43346331/67108864:ℚ) (5001847664161,5001847664188) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6985317/67108864:ℚ) (277093108537,277093108547) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (51734939/67108864:ℚ) (6620726733325,6620726733346) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw267,pw268,pw269,pw270]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt68 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw271 := cornerPower qLo qHi (1891923/4194304:ℚ) (2831320256220,2831320256247) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (3088813/4194304:ℚ) (6157561324075,6157561324098) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (843347/4194304:ℚ) (786738072876,786738072893) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (2564525/4194304:ℚ) (4585303199459,4585303199486) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw55,pw184,![pw271,pw272,pw273,pw274]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt50 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw275 := cornerPower qLo qHi (64383927/134217728:ℚ) (3121372334362,3121372334390) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (103388233/134217728:ℚ) (6612448454342,6612448454363) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (22440887/134217728:ℚ) (587284980029,587284980043) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (78222409/134217728:ℚ) (4249717480280,4249717480308) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw275,pw276,pw277,pw278]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw279 := cornerPower qLo qHi (33459153/67108864:ℚ) (3318343939946,3318343939974) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (50426927/67108864:ℚ) (6357386283801,6357386283823) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (8293329/67108864:ℚ) (363725062796,363725062807) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (42038319/67108864:ℚ) (4764741700510,4764741700537) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw279,pw280,pw281,pw282]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt72 pt68 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw283 := cornerPower qLo qHi (8998383/16777216:ℚ) (3725459119809,3725459119837) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (11973137/16777216:ℚ) (5858468008749,5858468008773) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (609775/16777216:ℚ) (52283756890,52283756895) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw283,pw284,pw285,pw284]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt73 pt70 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw286 := cornerPower qLo qHi (37219899/67108864:ℚ) (3928639286556,3928639286583) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (38277573/67108864:ℚ) (4107049014975,4107049015002) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (4723141/67108864:ℚ) (149022927949,149022927956) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (63443397/67108864:ℚ) (9148234382402,9148234382411) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw286,pw287,pw288,pw289]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt70 pt30 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw290 := cornerPower qLo qHi (20531145/33554432:ℚ) (4590598352976,4590598353003) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (21411895/33554432:ℚ) (4906616095840,4906616095867) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (4634679/33554432:ℚ) (433870200301,433870200313) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (29800503/33554432:ℚ) (8285767664562,8285767664576) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw290,pw291,pw292,pw293]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw294 := cornerPower qLo qHi (72068709/134217728:ℚ) (3732158242690,3732158242718) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (112480667/134217728:ℚ) (7557578337594,7557578337611) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (13348453/134217728:ℚ) (257790529573,257790529582) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (70537627/134217728:ℚ) (3607271678859,3607271678887) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw55,pw206,![pw294,pw295,pw296,pw297]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt55 pt72 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw298 := cornerPower qLo qHi (4662693/8388608:ℚ) (3942306941683,3942306941710) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (6871643/8388608:ℚ) (7289467258906,7289467258924) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (468389/8388608:ℚ) (103254763673,103254763679) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (4774491/8388608:ℚ) (4093173056987,4093173057014) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw38,pw206,![pw298,pw299,pw300,pw301]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt77 pt73 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw302 := cornerPower qLo qHi (41143935/67108864:ℚ) (4605073638377,4605073638404) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (59519361/67108864:ℚ) (8267785015269,8267785015282) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (799105/67108864:ℚ) (8917705643,8917705647) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (34353537/67108864:ℚ) (3460027455536,3460027455564) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw302,pw303,pw304,pw305]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw306 := cornerPower qLo qHi (39835923/67108864:ℚ) (4375201547552,4375201547579) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (52438765/67108864:ℚ) (6764053546842,6764053546863) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2107117/67108864:ℚ) (41462621320,41462621324) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (44050157/67108864:ℚ) (5131182481684,5131182481710) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw13,pw206,![pw306,pw307,pw308,pw309]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt78 pt74 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw310 := cornerPower qLo qHi (21839157/33554432:ℚ) (5062700901971,5062700901997) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (28492491/33554432:ℚ) (7716792106181,7716792106197) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3326667/33554432:ℚ) (256512686738,256512686748) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (20103883/33554432:ℚ) (4440107469442,4440107469470) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw310,pw311,pw312,pw313]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt79 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw314 := cornerPower qLo qHi (44904681/67108864:ℚ) (5289841171990,5289841172015) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (47370007/67108864:ℚ) (5757481059862,5757481059887) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (13815575/67108864:ℚ) (816703520853,816703520870) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (55758615/67108864:ℚ) (7455235741754,7455235741772) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw3,pw206,![pw314,pw315,pw316,pw317]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt80 pt76 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw318 := cornerPower qLo qHi (761673/1048576:ℚ) (6025006399144,6025006399168) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (811191/1048576:ℚ) (6657535159074,6657535159095) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (286903/1048576:ℚ) (1281977377026,1281977377047) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw318,pw319,pw320,pw319]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw321 := cornerPower qLo qHi (47357415/67108864:ℚ) (5755055516698,5755055516723) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (28140057/67108864:ℚ) (2522017610866,2522017610893) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (86860313/67108864:ℚ) (15051562294269,15051562294313) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw321,pw322,pw322,pw323]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt75 pt32 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw324 := cornerPower qLo qHi (25599903/33554432:ℚ) (6512512429759,6512512429781) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (16343137/33554432:ℚ) (3197678374655,3197678374683) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (41508961/33554432:ℚ) (14009989497613,14009989497648) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw324,pw325,pw325,pw326]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw327 := cornerPower qLo qHi (5766381/8388608:ℚ) (5520639606137,5520639606162) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (4719379/8388608:ℚ) (4018540705822,4018540705850) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (2622227/8388608:ℚ) (1583298671614,1583298671637) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (8913683/8388608:ℚ) (11010097316923,11010097316933) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw228,pw13,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (26907915/33554432:ℚ) (7047740284081,7047740284100) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (23423733/33554432:ℚ) (5657143666033,5657143666058) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (15035125/33554432:ℚ) (2801651803135,2801651803162) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (31812341/33554432:ℚ) (9189700596054,9189700596062) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw228,pw3,![pw331,pw332,pw333,pw334]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt83 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw335 := cornerPower qLo qHi (14721147/16777216:ℚ) (8128466279585,8128466279600) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (10444677/16777216:ℚ) (4718188421140,4718188421167) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (18833285/16777216:ℚ) (12010882454381,12010882454398) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw335,pw336,pw336,pw337]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt87 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw338 := cornerPower qLo qHi (48828717/67108864:ℚ) (6041008249629,6041008249652) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (68611795/67108864:ℚ) (10357276881753,10357276881759) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (9891539/67108864:ℚ) (480926037065,480926037078) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (26668755/67108864:ℚ) (2316238376994,2316238377020) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw38,pw228,![pw338,pw339,pw340,pw341]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt61 pt79 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw342 := cornerPower qLo qHi (6420387/8388608:ℚ) (6545463048474,6545463048496) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (8259677/8388608:ℚ) (9757492299539,9757492299544) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1968221/8388608:ℚ) (1004805927207,1004805927226) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (4065373/8388608:ℚ) (3172396313712,3172396313740) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw228,![pw342,pw343,pw344,pw345]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt89 pt81 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw346 := cornerPower qLo qHi (56513499/67108864:ℚ) (7615841724053,7615841724070) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (77704229/67108864:ℚ) (12615552360884,12615552360907) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (18983973/67108864:ℚ) (1351506094525,1351506094547) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw346,pw347,pw348,pw348]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt62 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw349 := cornerPower qLo qHi (29523939/33554432:ℚ) (8164221339645,8164221339659) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (37584925/33554432:ℚ) (11969644992609,11969644992626) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (12419101/33554432:ℚ) (2069357430652,2069357430676) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw349,pw350,pw351,pw351]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt91 pt90 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw352 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (47520705/67108864:ℚ) (5786538629112,5786538629137) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (61531199/67108864:ℚ) (8715081759124,8715081759135) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (11199551/67108864:ℚ) (585552725799,585552725814) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (36365375/67108864:ℚ) (3786643751422,3786643751450) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw13,pw352,![pw353,pw354,pw355,pw356]⟩

private def pw357 := cornerPower qLo qHi (52589463/67108864:ℚ) (6794888678093,6794888678114) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (56462441/67108864:ℚ) (7604939032827,7604939032844) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (22908009/67108864:ℚ) (1820335023263,1820335023287) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (48073833/67108864:ℚ) (5893654606636,5893654606660) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw3,pw352,![pw357,pw358,pw359,pw360]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt93 pt83 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw361 := cornerPower qLo qHi (28215927/33554432:ℚ) (7598410386540,7598410386557) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (30504329/33554432:ℚ) (8598068757868,8598068757879) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (13727113/33554432:ℚ) (2425291941915,2425291941941) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (22115721/33554432:ℚ) (5164692371801,5164692371827) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw3,pw228,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw365.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw365 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt90 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half false false

private def pw366 := cornerPower qLo qHi (53897475/67108864:ℚ) (7064694630767,7064694630786) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (63543037/67108864:ℚ) (9171016965836,9171016965844) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (21599997/67108864:ℚ) (1658370029732,1658370029755) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (38377213/67108864:ℚ) (4124006779899,4124006779926) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw206,pw228,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (61582257/67108864:ℚ) (8726546500334,8726546500345) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (72635471/67108864:ℚ) (11336353233064,11336353233076) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (30692431/67108864:ℚ) (2894084523277,2894084523304) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw206,pw0,![pw370,pw371,pw372,pw372]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt92 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half false true

private def pw373 := cornerPower qLo qHi (16029159/16777216:ℚ) (9302575976838,9302575976846) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (17525273/16777216:ℚ) (10715857993540,10715857993548) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (9136665/16777216:ℚ) (3816606356235,3816606356263) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw373,pw374,pw375,pw375]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt95 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 false check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw376 := cornerPower qLo qHi (15375153/16777216:ℚ) (8708216312252,8708216312263) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (13984975/16777216:ℚ) (7493689860850,7493689860867) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (9790671/16777216:ℚ) (4258586575331,4258586575358) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw228,pw228,![pw376,pw377,pw378,pw377]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_leaf box_111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt95 pt87 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw379 := cornerPower qLo qHi (57658221/67108864:ℚ) (7861789538727,7861789538742) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (51393683/67108864:ℚ) (6551642083918,6551642083940) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (34616467/67108864:ℚ) (3502094044560,3502094044588) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (59782291/67108864:ℚ) (8325747964526,8325747964540) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw228,pw352,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (62726979/67108864:ℚ) (8985042959372,8985042959381) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (46324925/67108864:ℚ) (5557458824625,5557458824650) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (71490749/67108864:ℚ) (11054493694492,11054493694503) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw352,![pw383,pw384,pw384,pw385]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt100 pt88 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw386 := cornerPower qLo qHi (33284685/33554432:ℚ) (9872883411082,9872883411085) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (25435571/33554432:ℚ) (6446376952365,6446376952387) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (33824179/33554432:ℚ) (10127715775187,10127715775191) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw0,pw228,![pw386,pw387,pw387,pw388]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw389 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (60274245/67108864:ℚ) (8434600121079,8434600121092) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (65554875/67108864:ℚ) (9635476024630,9635476024635) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (32000443/67108864:ℚ) (3091990738240,3091990738268) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (40389051/67108864:ℚ) (4471878871213,4471878871240) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw389,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (65343003/67108864:ℚ) (9586164341602,9586164341607) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (60486117/67108864:ℚ) (8481640556513,8481640556525) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (43708901/67108864:ℚ) (5068321224164,5068321224191) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (52097509/67108864:ℚ) (6694418847262,6694418847283) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw228,pw389,![pw394,pw395,pw396,pw397]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw240.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw240 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_leaf box_1111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt103 pt99 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw398 := cornerPower qLo qHi (34592697/33554432:ℚ) (10494850001126,10494850001132) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (32516167/33554432:ℚ) (9514027362677,9514027362683) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (24127559/33554432:ℚ) (5928918907605,5928918907629) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw228,pw0,![pw398,pw399,pw400,pw400]⟩

private def pw401 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw401.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw401 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_leaf box_1111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt98 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half false false

private def pw402 := cornerPower qLo qHi (64034991/67108864:ℚ) (9283807921517,9283807921524) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (53405521/67108864:ℚ) (6962763691667,6962763691687) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (45016913/67108864:ℚ) (5310811438918,5310811438943) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (61794129/67108864:ℚ) (8774180379958,8774180379969) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw389,pw228,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (71719773/67108864:ℚ) (11110675481622,11110675481633) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (62497955/67108864:ℚ) (8933103010994,8933103011004) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (54109347/67108864:ℚ) (7108761916794,7108761916813) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw389,pw0,![pw406,pw407,pw408,pw408]⟩

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_leaf box_1111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half false true

private def pw409 := cornerPower qLo qHi (9281769/8388608:ℚ) (11739365060138,11739365060154) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (7495447/8388608:ℚ) (8365799246633,8365799246646) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw409,pw410,pw410,pw410]⟩

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_leaf box_1111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt102 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 false check_1111110 check_1111111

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(23/50:ℚ), (13/50:ℚ), (4/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (6/25:ℚ), (3/25:ℚ)], ![(23/50:ℚ), (9/50:ℚ), (4/25:ℚ), (1/5:ℚ)], ![(19/50:ℚ), (13/50:ℚ), (6/25:ℚ), (3/25:ℚ)], ![(19/50:ℚ), (13/50:ℚ), (4/25:ℚ), (1/5:ℚ)], ![(19/50:ℚ), (9/50:ℚ), (6/25:ℚ), (1/5:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(67563823/250000000:ℚ), (69696627/200000000:ℚ), (381261573/1000000000:ℚ)], ![(331332509/1000000000:ℚ), (289037063/1000000000:ℚ), (94907607/250000000:ℚ)], ![(328487623/1000000000:ℚ), (345879547/1000000000:ℚ), (32563283/100000000:ℚ)], ![(313592571/1000000000:ℚ), (162419981/500000000:ℚ), (361567467/1000000000:ℚ)], ![(39761161/125000000:ℚ), (86642919/250000000:ℚ), (83834759/250000000:ℚ)], ![(340913947/1000000000:ℚ), (326803641/1000000000:ℚ), (83070603/250000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHigherCornerChart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
      let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let centralW : Fin 6 → Fin 4 → ℚ := ![![7/20, 27/80, 3/16, 1/8], ![7/20, 21/80, 21/80, 1/8], ![7/20, 21/80, 3/16, 1/5], ![11/40, 27/80, 21/80, 1/8], ![11/40, 27/80, 3/16, 1/5], ![11/40, 21/80, 21/80, 1/5]]
      let centralA : Fin 6 → Fin 3 → ℚ := ![![292143257/1000000000, 44136353/125000000, 354765919/1000000000], ![327922867/1000000000, 327922867/1000000000, 172077133/500000000], ![320111897/1000000000, 335847377/1000000000, 172020363/500000000], ![163156769/500000000, 170565973/500000000, 83138629/250000000], ![39578947/125000000, 346081941/1000000000, 337286483/1000000000], ![335014151/1000000000, 66343351/200000000, 166634547/500000000]]
      let higherW : Fin 6 → Fin 4 → ℚ := ![![23/50, 13/50, 4/25, 3/25], ![23/50, 9/50, 6/25, 3/25], ![23/50, 9/50, 4/25, 1/5], ![19/50, 13/50, 6/25, 3/25], ![19/50, 13/50, 4/25, 1/5], ![19/50, 9/50, 6/25, 1/5]]
      let higherA : Fin 6 → Fin 3 → ℚ := ![![67563823/250000000, 69696627/200000000, 381261573/1000000000], ![331332509/1000000000, 289037063/1000000000, 94907607/250000000], ![328487623/1000000000, 345879547/1000000000, 32563283/100000000], ![313592571/1000000000, 162419981/500000000, 361567467/1000000000], ![39761161/125000000, 86642919/250000000, 83834759/250000000], ![340913947/1000000000, 326803641/1000000000, 83070603/250000000]]
      (∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(centralW j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(centralA j k:ℝ)*|z k|^q) ∧
      (∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(higherW j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(higherA j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  refine ⟨⟨cornerShift 1 HlawkaCentralCornerChart1.center x y, ?_⟩,
    ⟨cornerShift 1 HlawkaHigherCornerChart1.center x y, ?_⟩⟩
  · intro j
    have H := HlawkaCentralCornerChart1.verified x y hx hy j
    fin_cases j <;> exact H
  · intro j
    have H := HlawkaHigherCornerChart1.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

