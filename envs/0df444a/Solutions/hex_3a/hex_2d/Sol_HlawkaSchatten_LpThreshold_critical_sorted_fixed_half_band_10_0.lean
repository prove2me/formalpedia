-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_fixed_half_band_10_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:48:32.539094+00:00
-- url     : https://prove2.me/submissions/74b63f89-0572-4a72-a777-5686fbfd73dc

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

namespace HlawkaHalfDirectBox10Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(721/1000:ℚ), (223/1000:ℚ), (7/125:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(23721/100000:ℚ), (38223/100000:ℚ), (4757/12500:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)] ![(23721/100000:ℚ), (33223/100000:ℚ), (2691/6250:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)] ![(18721/100000:ℚ), (40723/100000:ℚ), (10139/25000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)] ![(18721/100000:ℚ), (38223/100000:ℚ), (2691/6250:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)] ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)] ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)] ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)]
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

private def diagRadius : ℚ := (1/32:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (721/1000:ℚ) (5954327553014,5954327553038) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1279/1000:ℚ) (14770180593847,14770180593888) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (97/200:ℚ) (3176233632851,3176233632879) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (203/200:ℚ) (10238785258593,10238785258598) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (197/200:ℚ) (9763300837538,9763300837542) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (2107/4000:ℚ) (3620375708914,3620375708942) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3893/4000:ℚ) (9579352070741,9579352070747) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (4107/4000:ℚ) (10427282453758,10427282453764) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1163/4000:ℚ) (1411558492362,1411558492384) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2837/4000:ℚ) (5801263016878,5801263016902) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (3163/4000:ℚ) (6892804429765,6892804429786) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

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

private def pw15 := cornerPower qLo qHi (367/1000:ℚ) (2041794532579,2041794532603) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (883/1000:ℚ) (8210124475531,8210124475545) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1117/1000:ℚ) (11916877566055,11916877566072) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw15,pw16,pw17,pw15]⟩

private def pw18 := cornerPower qLo qHi (691/4000:ℚ) (618495031363,618495031378) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (2309/4000:ℚ) (4185726003170,4185726003198) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3691/4000:ℚ) (8803584451302,8803584451312) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2691/4000:ℚ) (5335247611634,5335247611659) (by decide +kernel)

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

private def pw25 := cornerPower qLo qHi (249/1000:ℚ) (1104075079172,1104075079191) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (751/1000:ℚ) (6351758297106,6351758297128) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1249/1000:ℚ) (14224854857814,14224854857851) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw25,pw26,pw27,pw25]⟩

private def pw28 := cornerPower qLo qHi (219/4000:ℚ) (100088952814,100088952820) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1781/4000:ℚ) (2773641988321,2773641988347) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4219/4000:ℚ) (10881559557047,10881559557056) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (2219/4000:ℚ) (3930102108182,3930102108209) (by decide +kernel)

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

private def pw32 := cornerPower qLo qHi (133/400:ℚ) (1746054105318,1746054105342) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (267/400:ℚ) (5269408236695,5269408236720) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (533/400:ℚ) (15761330109855,15761330109906) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw32,pw33,pw32,pw34]⟩

private def pw35 := cornerPower qLo qHi (193/2000:ℚ) (245761512491,245761512500) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (807/2000:ℚ) (2372885540923,2372885540949) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1193/2000:ℚ) (4409110412651,4409110412679) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2193/2000:ℚ) (11572100262445,11572100262459) (by decide +kernel)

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

private def pw39 := cornerPower qLo qHi (1549/8000:ℚ) (741072344030,741072344046) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (4451/8000:ℚ) (3948364205461,3948364205488) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (5549/8000:ℚ) (5600008254400,5600008254425) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (7549/8000:ℚ) (9121327616447,9121327616456) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (121/1600:ℚ) (167003929010,167003929018) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (679/1600:ℚ) (2570380269329,2570380269356) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (1321/1600:ℚ) (7380808101971,7380808101989) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw45]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def pw46 := cornerPower qLo qHi (339/8000:ℚ) (66683805277,66683805282) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2339/8000:ℚ) (1424082990047,1424082990069) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (7661/8000:ℚ) (9336745770153,9336745770161) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5661/8000:ℚ) (5780210484242,5780210484266) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw50 := cornerPower qLo qHi (43/2000:ℚ) (22749795196,22749795200) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (543/2000:ℚ) (1266328613057,1266328613078) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1457/2000:ℚ) (6052795557856,6052795557880) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (1957/2000:ℚ) (9661382345842,9661382345847) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw50,pw51,pw52,pw53]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw54 := cornerPower qLo qHi (133/8000:ℚ) (15134704352,15134704355) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (2867/8000:ℚ) (1966264670470,1966264670495) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (7133/8000:ℚ) (8337593434236,8337593434249) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (6133/8000:ℚ) (6562485362091,6562485362113) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (433/16000:ℚ) (32761360470,32761360474) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (5567/16000:ℚ) (1876275711491,1876275711515) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (12433/16000:ℚ) (6704660477155,6704660477176) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (14433/16000:ℚ) (8492816400290,8492816400303) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (511/16000:ℚ) (42596414243,42596414248) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (4511/16000:ℚ) (1344351627592,1344351627613) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (13489/16000:ℚ) (7629402351079,7629402351095) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw62,pw63,pw64,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw67 := cornerPower qLo qHi (291/3200:ℚ) (223690076628,223690076637) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (691/3200:ℚ) (880916919988,880916920006) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2909/3200:ℚ) (8597508923269,8597508923281) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2509/3200:ℚ) (6800640137205,6800640137226) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw67,pw68,pw69,pw70]⟩

private def gap5Cap : ℚ := pw65.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt12 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (161/2000:ℚ) (184385812871,184385812879) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (411/2000:ℚ) (814390152526,814390152543) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1589/2000:ℚ) (6944685459697,6944685459717) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1839/2000:ℚ) (8754490272609,8754490272620) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw71,pw72,pw73,pw74]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt13 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw75 := cornerPower qLo qHi (983/16000:ℚ) (120146904534,120146904541) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3983/16000:ℚ) (1103635875074,1103635875093) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (14017/16000:ℚ) (8108121979185,8108121979200) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (13017/16000:ℚ) (7210626029013,7210626029032) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (1799/32000:ℚ) (104377900448,104377900454) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7799/32000:ℚ) (1067190533843,1067190533862) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (26201/32000:ℚ) (7284074179383,7284074179402) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (28201/32000:ℚ) (8184809742320,8184809742334) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (2743/32000:ℚ) (203687884817,203687884825) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (6743/32000:ℚ) (847412572577,847412572594) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (27257/32000:ℚ) (7754835912952,7754835912968) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw83,pw84,pw85,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw87.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt19 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw88 := cornerPower qLo qHi (3687/32000:ℚ) (325498805887,325498805898) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (5687/32000:ℚ) (646927087094,646927087109) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (28313/32000:ℚ) (8236390176748,8236390176762) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (26313/32000:ℚ) (7333486565445,7333486565463) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw65,pw24,![pw88,pw89,pw90,pw91]⟩

private def gap7Cap : ℚ := pw86.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw92 := cornerPower qLo qHi (11/100:ℚ) (302442871709,302442871719) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (69/400:ℚ) (617076975766,617076975780) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (331/400:ℚ) (7407392671136,7407392671154) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (89/100:ℚ) (8313522152713,8313522152726) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw24,pw65,![pw92,pw93,pw94,pw95]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt21 pt18 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw96 := cornerPower qLo qHi (6263/64000:ℚ) (251271200943,251271200952) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (12263/64000:ℚ) (728882401252,728882401268) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (53737/64000:ℚ) (7580379596132,7580379596149) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (55737/64000:ℚ) (8032386209177,8032386209191) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw86,pw65,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (8151/64000:ℚ) (381511442032,381511442044) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (10151/64000:ℚ) (540195821277,540195821291) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (55849/64000:ℚ) (8057983447117,8057983447131) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (53849/64000:ℚ) (7605436022963,7605436022980) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw86,pw24,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw105 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw105.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw105 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw106 := cornerPower qLo qHi (7207/64000:ℚ) (313892705968,313892705978) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (11207/64000:ℚ) (631936981068,631936981083) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (54793/64000:ℚ) (7817835385073,7817835385089) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw106,pw107,pw108,pw108]⟩

private def pw109 := cornerPower qLo qHi (499/4000:ℚ) (369197011035,369197011046) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (39/250:ℚ) (526178072415,526178072429) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (211/250:ℚ) (7642853587990,7642853588007) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (3501/4000:ℚ) (8096206549556,8096206549570) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw24,pw86,![pw109,pw110,pw111,pw112]⟩

private def gap9Cap : ℚ := pw104.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw104 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def pw113 := cornerPower qLo qHi (279/2000:ℚ) (440739725570,440739725582) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1721/2000:ℚ) (7881022785560,7881022785575) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw24,pw24,![pw113,pw113,pw114,pw114]⟩

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_leaf box_001111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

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

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw115 := cornerPower qLo qHi (131/1000:ℚ) (398940479476,398940479487) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (619/1000:ℚ) (4675601509236,4675601509263) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1381/1000:ℚ) (16680218041795,16680218041855) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw115,pw116,pw117,pw115]⟩

private def pw118 := cornerPower qLo qHi (253/4000:ℚ) (125813110368,125813110375) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1253/4000:ℚ) (1588569664623,1588569664645) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (4747/4000:ℚ) (13117667172927,13117667172954) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1747/4000:ℚ) (2690188173615,2690188173642) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw118,pw119,pw120,pw121]⟩

private def gap10Cap : ℚ := pw22.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_leaf box_01000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt29 pt7 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw122 := cornerPower qLo qHi (13/1000:ℚ) (10248750937,10248750940) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (487/1000:ℚ) (3197018290774,3197018290802) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1513/1000:ℚ) (19276933851078,19276933851166) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw122,pw123,pw124,pw122]⟩

private def pw125 := cornerPower qLo qHi (29/160:ℚ) (667418849799,667418849814) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (211/160:ℚ) (15504330344058,15504330344106) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (51/160:ℚ) (1633003730526,1633003730549) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw125,pw125,pw126,pw127]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw23.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw128 := cornerPower qLo qHi (223/1000:ℚ) (927016888040,927016888058) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1777/1000:ℚ) (24873975943472,24873975943627) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw128,pw128,pw129,pw128]⟩

private def pw130 := cornerPower qLo qHi (1669/4000:ℚ) (2502317667516,2502317667542) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (331/4000:ℚ) (192620660085,192620660093) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (6331/4000:ℚ) (20704323884701,20704323884806) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw130,pw131,pw132,pw131]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw133 := cornerPower qLo qHi (1283/8000:ℚ) (549757835314,549757835327) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (8717/8000:ℚ) (11457312023471,11457312023485) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (4717/8000:ℚ) (4328838542043,4328838542070) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw133,pw133,pw134,pw135]⟩

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt30 pt12 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw136 := cornerPower qLo qHi (2227/8000:ℚ) (1317527657212,1317527657233) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (227/8000:ℚ) (35315175435,35315175440) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (9773/8000:ℚ) (13733882581708,13733882581741) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (3773/8000:ℚ) (3038527678334,3038527678362) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw136,pw137,pw138,pw139]⟩

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw140 := cornerPower qLo qHi (811/8000:ℚ) (265728234093,265728234102) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1811/8000:ℚ) (949352083444,949352083462) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8189/8000:ℚ) (10377026386639,10377026386644) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (5189/8000:ℚ) (5035203631248,5035203631274) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (2399/16000:ℚ) (494138478075,494138478088) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (15601/16000:ℚ) (9607642866369,9607642866375) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (11601/16000:ℚ) (6007590402059,6007590402083) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw144,pw144,pw145,pw146]⟩

private def gap13Cap : ℚ := pw65.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt37 pt17 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw147 := cornerPower qLo qHi (3343/16000:ℚ) (836087024023,836087024040) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (1343/16000:ℚ) (197020155924,197020155932) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (16657/16000:ℚ) (10658597874016,10658597874024) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (10657/16000:ℚ) (5251433451810,5251433451836) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw147,pw148,pw149,pw150]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt35 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw151 := cornerPower qLo qHi (1927/16000:ℚ) (349173934028,349173934039) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (2927/16000:ℚ) (677294432548,677294432564) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (15073/16000:ℚ) (9097400674053,9097400674062) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (12073/16000:ℚ) (6399580506317,6399580506339) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw151,pw152,pw153,pw154]⟩

private def pw155 := cornerPower qLo qHi (4631/32000:ℚ) (467157463763,467157463776) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (29369/32000:ℚ) (8728567988094,8728567988105) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (25369/32000:ℚ) (6920888831671,6920888831691) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw155,pw155,pw156,pw157]⟩

private def gap15Cap : ℚ := pw86.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101000 : CornerCheck form profiles criticalQ box_0110101000 :=
  cornerCheck_leaf box_0110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt40 pt22 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw158 := cornerPower qLo qHi (223/1280:ℚ) (626850338086,626850338101) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (143/1280:ℚ) (309967037148,309967037158) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1217/1280:ℚ) (9231209059584,9231209059592) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (977/1280:ℚ) (6517176470072,6517176470094) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw158,pw159,pw160,pw161]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw87.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw87 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101001 : CornerCheck form profiles criticalQ box_0110101001 :=
  cornerCheck_leaf box_0110101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt38 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def box_011010101000 : RayRectangle := box_01101010100.half false false

private def pw162 := cornerPower qLo qHi (4159/32000:ℚ) (393974355322,393974355334) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5159/32000:ℚ) (554349126306,554349126320) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (28841/32000:ℚ) (8481161351648,8481161351660) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (25841/32000:ℚ) (7126085549051,7126085549070) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw65,pw86,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (1819/12800:ℚ) (453877654774,453877654786) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (11381/12800:ℚ) (8300802534587,8300802534600) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (10581/12800:ℚ) (7395203698075,7395203698093) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw166,pw166,pw167,pw168]⟩

private def gap17Cap : ℚ := pw104.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw104 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101000 : CornerCheck form profiles criticalQ box_011010101000 :=
  cornerCheck_leaf box_011010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt43 pt25 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_011010101001 : RayRectangle := box_01101010100.half false true

private def box_0110101010010 : RayRectangle := box_011010101001.half true false

private def pw169 := cornerPower qLo qHi (8623/64000:ℚ) (417115114496,417115114508) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (9623/64000:ℚ) (496343933603,496343933616) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (56377/64000:ℚ) (8179060418437,8179060418451) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (53377/64000:ℚ) (7500047992325,7500047992342) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw86,pw104,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (47/320:ℚ) (478237500692,478237500705) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (21/160:ℚ) (400147843104,400147843116) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (139/160:ℚ) (8001116192457,8001116192472) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (273/320:ℚ) (7774235045229,7774235045245) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw24,pw104,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap18Cap : ℚ := pw177.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw177 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010010 : CornerCheck form profiles criticalQ box_0110101010010 :=
  cornerCheck_leaf box_0110101010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt45 pt28 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_0110101010011 : RayRectangle := box_011010101001.half true true

private def pw178 := cornerPower qLo qHi (617/4000:ℚ) (516853354993,516853355007) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (123/1000:ℚ) (361022051317,361022051328) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (877/1000:ℚ) (8121878586502,8121878586517) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (3383/4000:ℚ) (7667985952815,7667985952832) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw24,pw86,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw182.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw182 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010011 : CornerCheck form profiles criticalQ box_0110101010011 :=
  cornerCheck_leaf box_0110101010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_011010101001 : CornerCheck form profiles criticalQ box_011010101001 :=
  cornerCheck_split box_011010101001 true check_0110101010010 check_0110101010011

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_split box_01101010100 false check_011010101000 check_011010101001

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def pw183 := cornerPower qLo qHi (10039/64000:ℚ) (530779668617,530779668630) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8039/64000:ℚ) (373236185868,373236185879) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (57961/64000:ℚ) (8546271960902,8546271960914) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (51961/64000:ℚ) (7187154376917,7187154376936) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw86,pw65,![pw183,pw184,pw185,pw186]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw105.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw105 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_leaf box_011010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt41 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def pw187 := cornerPower qLo qHi (169/1000:ℚ) (597350704882,597350704897) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (213/2000:ℚ) (287333062671,287333062681) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1787/2000:ℚ) (8365399893889,8365399893902) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (831/1000:ℚ) (7457111514031,7457111514048) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw24,pw65,![pw187,pw188,pw189,pw190]⟩

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_leaf box_011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw191 := cornerPower qLo qHi (11927/64000:ℚ) (697483735863,697483735879) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5927/64000:ℚ) (230243220141,230243220149) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (60073/64000:ℚ) (9045081741774,9045081741783) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (50073/64000:ℚ) (6777670671777,6777670671798) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw86,pw22,![pw191,pw192,pw193,pw194]⟩

private theorem check_01101010110 : CornerCheck form profiles criticalQ box_01101010110 :=
  cornerCheck_leaf box_01101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt48 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def pw195 := cornerPower qLo qHi (397/2000:ℚ) (770862188351,770862188367) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (147/2000:ℚ) (159627585949,159627585957) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (1853/2000:ℚ) (8860357387766,8860357387776) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1603/2000:ℚ) (7041913618075,7041913618094) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw195,pw196,pw197,pw198]⟩

private theorem check_01101010111 : CornerCheck form profiles criticalQ box_01101010111 :=
  cornerCheck_leaf box_01101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw199 := cornerPower qLo qHi (7463/32000:ℚ) (995242234755,995242234773) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1463/32000:ℚ) (75214190678,75214190683) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (32537/32000:ℚ) (10267278972921,10267278972926) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (22537/32000:ℚ) (5736979786592,5736979786616) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw199,pw200,pw201,pw202]⟩

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt39 pt42 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def pw203 := cornerPower qLo qHi (103/400:ℚ) (1164404862411,1164404862431) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3/400:ℚ) (4285996243,4285996246) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (397/400:ℚ) (9881388842872,9881388842876) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (297/400:ℚ) (6238191961152,6238191961175) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw203,pw204,pw205,pw206]⟩

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_leaf box_011010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw207 := cornerPower qLo qHi (5231/16000:ℚ) (1699983929831,1699983929854) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (769/16000:ℚ) (81416514762,81416514768) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (18769/16000:ℚ) (12878682181960,12878682181985) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (8769/16000:ℚ) (3855276066708,3855276066736) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw207,pw208,pw209,pw210]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt39 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def pw211 := cornerPower qLo qHi (751/2000:ℚ) (2117252765700,2117252765725) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (249/2000:ℚ) (368025026389,368025026401) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (2249/2000:ℚ) (12043946919146,12043946919164) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1249/2000:ℚ) (4741618285947,4741618285973) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw211,pw212,pw213,pw214]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw215 := cornerPower qLo qHi (823/1600:ℚ) (3486497780733,3486497780761) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (377/1600:ℚ) (1011566431081,1011566431099) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (2377/1600:ℚ) (18727061385115,18727061385197) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw215,pw216,pw217,pw216]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt34 pt36 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def pw218 := cornerPower qLo qHi (1223/2000:ℚ) (4586130422674,4586130422701) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (777/2000:ℚ) (2234601928388,2234601928414) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (2777/2000:ℚ) (16824024065621,16824024065683) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw218,pw219,pw220,pw219]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw221 := cornerPower qLo qHi (553/4000:ℚ) (434496688961,434496688973) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1447/4000:ℚ) (1995694658493,1995694658518) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (6553/4000:ℚ) (21866765161056,21866765161174) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw221,pw222,pw221,pw223]⟩

private def pw224 := cornerPower qLo qHi (391/4000:ℚ) (250826226242,250826226251) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1609/4000:ℚ) (2361245127518,2361245127544) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (5609/4000:ℚ) (17088849708890,17088849708955) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw224,pw224,pw225,pw226]⟩

private def gap21Cap : ℚ := pw13.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt9 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw227 := cornerPower qLo qHi (1/1600:ℚ) (83481448,83481451) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (401/1600:ℚ) (1115517002858,1115517002878) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (799/1600:ℚ) (3326731737765,3326731737793) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1999/1600:ℚ) (14231624626019,14231624626056) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (949/8000:ℚ) (340881973135,340881973146) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (5051/8000:ℚ) (4824618622018,4824618622045) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (9051/8000:ℚ) (12160863556481,12160863556500) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw231,pw231,pw232,pw233]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw234 := cornerPower qLo qHi (1121/16000:ℚ) (147957851710,147957851718) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3121/16000:ℚ) (749811451316,749811451332) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (10879/16000:ℚ) (5425873170573,5425873170598) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (16879/16000:ℚ) (10884625643895,10884625643905) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (413/3200:ℚ) (389629167535,389629167547) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2387/3200:ℚ) (6284028442467,6284028442490) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (3187/3200:ℚ) (9935687448926,9935687448929) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw238,pw238,pw239,pw240]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt18 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw241 := cornerPower qLo qHi (3353/32000:ℚ) (280018164949,280018164959) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5353/32000:ℚ) (587750537948,587750537962) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (24647/32000:ℚ) (6611310882774,6611310882796) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (30647/32000:ℚ) (9338194551218,9338194551225) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (4297/32000:ℚ) (414893918253,414893918265) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (25703/32000:ℚ) (7065862822635,7065862822655) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (29703/32000:ℚ) (8886423306375,8886423306385) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw245,pw245,pw246,pw247]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt23 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw248 := cornerPower qLo qHi (7817/64000:ℚ) (357032343675,357032343686) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (9817/64000:ℚ) (512296816279,512296816293) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (52183/64000:ℚ) (7235884047736,7235884047754) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (58183/64000:ℚ) (8598211584051,8598211584062) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw86,pw65,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (8761/64000:ℚ) (427744771737,427744771749) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (53239/64000:ℚ) (7469338027833,7469338027851) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (57239/64000:ℚ) (8378155937488,8378155937501) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw252,pw252,pw253,pw254]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt27 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def pw255 := cornerPower qLo qHi (1941/12800:ℚ) (503064174722,503064174735) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (1541/12800:ℚ) (348958561199,348958561210) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (10859/12800:ℚ) (7705516625499,7705516625516) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (11259/12800:ℚ) (8160213104370,8160213104384) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw86,pw24,![pw255,pw256,pw257,pw258]⟩

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_leaf box_100101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt28 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw259 := cornerPower qLo qHi (5241/32000:ℚ) (568379220418,568379220432) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3241/32000:ℚ) (265338848748,265338848757) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (26759/32000:ℚ) (7531473570442,7531473570460) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (28759/32000:ℚ) (8442974274916,8442974274928) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw65,pw24,![pw259,pw260,pw261,pw262]⟩

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt68 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw263 := cornerPower qLo qHi (2537/16000:ℚ) (539942806961,539942806975) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (1537/16000:ℚ) (243997884509,243997884518) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (12463/16000:ℚ) (6730319929948,6730319929969) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (15463/16000:ℚ) (9473293364520,9473293364527) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw263,pw264,pw265,pw266]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt65 pt63 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def pw267 := cornerPower qLo qHi (3009/16000:ℚ) (707613660201,707613660216) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1009/16000:ℚ) (125222489531,125222489538) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (12991/16000:ℚ) (7187812075722,7187812075740) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (14991/16000:ℚ) (9019083255201,9019083255210) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw267,pw268,pw269,pw270]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw271 := cornerPower qLo qHi (1421/8000:ℚ) (646386276318,646386276333) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (421/8000:ℚ) (94002076422,94002076428) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (5579/8000:ℚ) (5648070036359,5648070036384) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (8579/8000:ℚ) (11171162033690,11171162033701) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw271,pw272,pw273,pw274]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt61 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw275 := cornerPower qLo qHi (1893/8000:ℚ) (1018379306892,1018379306910) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (107/8000:ℚ) (10721262287,10721262291) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (6107/8000:ℚ) (6518445233804,6518445233826) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (8107/8000:ℚ) (10212816493706,10212816493711) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw275,pw276,pw277,pw278]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw279 := cornerPower qLo qHi (863/4000:ℚ) (879704880347,879704880365) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (137/4000:ℚ) (47587398318,47587398322) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (2137/4000:ℚ) (3702416653692,3702416653720) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (5137/4000:ℚ) (14866389294189,14866389294232) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw279,pw280,pw281,pw282]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt59 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def pw283 := cornerPower qLo qHi (267/800:ℚ) (1756469412230,1756469412253) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (133/800:ℚ) (582018035105,582018035119) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (533/800:ℚ) (5253776703298,5253776703324) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (933/800:ℚ) (12760340733818,12760340733842) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw283,pw284,pw285,pw286]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw287 := cornerPower qLo qHi (7/125:ℚ) (103734917251,103734917257) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (243/125:ℚ) (28679577367947,28679577368153) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw287,pw287,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (73/250:ℚ) (1421189097880,1421189097902) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (26/125:ℚ) (830148825980,830148825997) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (427/250:ℚ) (23360629956544,23360629956680) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw289,pw290,pw290,pw291]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw292 := cornerPower qLo qHi (41/100:ℚ) (2433755428511,2433755428537) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (17/50:ℚ) (1808887895926,1808887895949) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (159/100:ℚ) (20854841322773,20854841322879) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw292,pw293,pw293,pw294]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt74 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw295 := cornerPower qLo qHi (66/125:ℚ) (3634002052334,3634002052362) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (59/125:ℚ) (3042357844485,3042357844512) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (184/125:ℚ) (18455575078704,18455575078783) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw295,pw296,pw296,pw297]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw298 := cornerPower qLo qHi (10177/64000:ℚ) (542390443852,542390443866) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (7177/64000:ℚ) (311824291474,311824291484) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (54823/64000:ℚ) (7824620718986,7824620719002) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (55823/64000:ℚ) (8052038552412,8052038552426) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw86,pw104,![pw298,pw299,pw300,pw301]⟩

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_leaf box_1100000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt46 pt68 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw302 := cornerPower qLo qHi (10649/64000:ℚ) (582798518619,582798518633) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (6649/64000:ℚ) (276255165057,276255165067) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (55351/64000:ℚ) (7944397718681,7944397718697) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw86,pw86,![pw302,pw303,pw304,pw304]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw305 := cornerPower qLo qHi (5713/32000:ℚ) (651621101523,651621101538) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2713/32000:ℚ) (200168343632,200168343640) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (27287/32000:ℚ) (7768368304869,7768368304885) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (28287/32000:ℚ) (8224405490028,8224405490042) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw65,pw86,![pw305,pw306,pw307,pw308]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt81 pt69 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw309 := cornerPower qLo qHi (11593/64000:ℚ) (666780614463,666780614478) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (5593/64000:ℚ) (210020396557,210020396566) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (56407/64000:ℚ) (8185959786013,8185959786027) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (54407/64000:ℚ) (7730724765870,7730724765887) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw86,pw65,![pw309,pw310,pw311,pw312]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt49 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw313 := cornerPower qLo qHi (1237/6400:ℚ) (738988163901,738988163917) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (437/6400:ℚ) (142040283905,142040283912) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (5563/6400:ℚ) (8007959791534,8007959791549) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw313,pw314,pw315,pw315]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def pw316 := cornerPower qLo qHi (13481/64000:ℚ) (846914659372,846914659389) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (3481/64000:ℚ) (99049670482,99049670489) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (58519/64000:ℚ) (8677043598908,8677043598919) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (52519/64000:ℚ) (7309867946805,7309867946823) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw86,pw22,![pw316,pw317,pw318,pw319]⟩

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_leaf box_11000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt51 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def pw320 := cornerPower qLo qHi (7129/32000:ℚ) (925576016713,925576016731) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (1129/32000:ℚ) (49878300613,49878300618) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (28871/32000:ℚ) (8495148118827,8495148118839) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (26871/32000:ℚ) (7581497535761,7581497535778) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw320,pw321,pw322,pw323]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw324 := cornerPower qLo qHi (3481/16000:ℚ) (891447034355,891447034373) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (481/16000:ℚ) (38701415224,38701415229) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (13519/16000:ℚ) (7656313567897,7656313567914) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (14519/16000:ℚ) (8573163121986,8573163121998) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw324,pw325,pw326,pw327]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt84 pt71 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw328 := cornerPower qLo qHi (3953/16000:ℚ) (1090489774413,1090489774433) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (47/16000:ℚ) (970152217,970152220) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (14047/16000:ℚ) (8135643798740,8135643798755) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw328,pw329,pw330,pw330]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw331 := cornerPower qLo qHi (9017/32000:ℚ) (1343170957280,1343170957301) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (983/32000:ℚ) (40048968177,40048968181) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (30983/32000:ℚ) (9500982224604,9500982224610) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (24983/32000:ℚ) (6754729900139,6754729900159) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw331,pw332,pw333,pw334]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt53 pt86 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw335 := cornerPower qLo qHi (4897/16000:ℚ) (1531187320425,1531187320447) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1103/16000:ℚ) (144210064729,144210064736) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (15103/16000:ℚ) (9126115787887,9126115787895) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (13103/16000:ℚ) (7286277459562,7286277459580) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw335,pw336,pw337,pw338]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt89 pt88 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw339 := cornerPower qLo qHi (473/1600:ℚ) (1449254249173,1449254249195) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (127/1600:ℚ) (180318375556,180318375564) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1327/1600:ℚ) (7434012500036,7434012500053) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1527/1600:ℚ) (9286572674046,9286572674053) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw339,pw340,pw341,pw342]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt88 pt73 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw343 := cornerPower qLo qHi (2837/8000:ℚ) (1933754338958,1933754338982) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1163/8000:ℚ) (470519497453,470519497466) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (7163/8000:ℚ) (8393240507988,8393240508001) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw343,pw344,pw345,pw345]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def pw346 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (633/2000:ℚ) (1614771489491,1614771489514) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (117/2000:ℚ) (111170172232,111170172239) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (2117/2000:ℚ) (10942941838024,10942941838033) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1367/2000:ℚ) (5471000439289,5471000439314) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw24,pw346,![pw347,pw348,pw349,pw350]⟩

private def pw351 := cornerPower qLo qHi (5841/16000:ℚ) (2024736259056,2024736259081) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (2159/16000:ℚ) (418112243392,418112243404) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (16159/16000:ℚ) (10157962816601,10157962816605) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (12159/16000:ℚ) (6471983537281,6471983537303) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw22,pw346,![pw351,pw352,pw353,pw354]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw23.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt93 pt90 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw355 := cornerPower qLo qHi (1357/3200:ℚ) (2567380947668,2567380947695) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (643/3200:ℚ) (785919041553,785919041569) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (3443/3200:ℚ) (11230039229203,11230039229215) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2243/3200:ℚ) (5693868985347,5693868985371) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw359.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw359 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt55 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw360 := cornerPower qLo qHi (3781/8000:ℚ) (3048745411058,3048745411085) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (2219/8000:ℚ) (1310034036059,1310034036080) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (8219/8000:ℚ) (10437344417379,10437344417385) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (6219/8000:ℚ) (6708934540254,6708934540275) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw360,pw361,pw362,pw363]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt95 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw364 := cornerPower qLo qHi (1571/4000:ℚ) (2273470835580,2273470835606) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (929/4000:ℚ) (988697865656,988697865674) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (2929/4000:ℚ) (6102252767668,6102252767692) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (4429/4000:ℚ) (11752432292008,11752432292024) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw364,pw365,pw366,pw367]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt91 pt75 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw368 := cornerPower qLo qHi (1807/4000:ℚ) (2838092373287,2838092373314) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1193/4000:ℚ) (1469703470882,1469703470904) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (3193/4000:ℚ) (6996709931125,6996709931144) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4193/4000:ℚ) (10775465809682,10775465809690) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw368,pw369,pw370,pw371]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt92 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def pw372 := cornerPower qLo qHi (3309/8000:ℚ) (2467948674652,2467948674678) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (1691/8000:ℚ) (851599305643,851599305660) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (7691/8000:ℚ) (9394761689439,9394761689446) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (6691/8000:ℚ) (7533704176134,7533704176152) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw13,pw346,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (6451/16000:ℚ) (2369973457136,2369973457161) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (3549/16000:ℚ) (919204965043,919204965061) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (13549/16000:ℚ) (7683259740594,7683259740610) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (15549/16000:ℚ) (9556936444603,9556936444608) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw346,pw13,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (1479/3200:ℚ) (2942723173182,2942723173209) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (921/3200:ℚ) (1389021862039,1389021862060) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (2921/3200:ℚ) (8653788720454,8653788720466) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw346,pw346,![pw380,pw381,pw382,pw382]⟩

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_leaf box_11001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half true true

private def pw383 := cornerPower qLo qHi (8339/16000:ℚ) (3559967953749,3559967953777) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (5661/16000:ℚ) (1926736828079,1926736828103) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (15661/16000:ℚ) (9666273237200,9666273237205) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (13661/16000:ℚ) (7784167098302,7784167098318) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw346,pw3,![pw383,pw384,pw385,pw386]⟩

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_leaf box_11001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt96 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw387 := cornerPower qLo qHi (2043/4000:ℚ) (3447634490846,3447634490873) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1457/4000:ℚ) (2017598519284,2017598519309) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (3457/4000:ℚ) (7935527596798,7935527596813) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (3957/4000:ℚ) (9830153046119,9830153046123) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw346,![pw387,pw388,pw389,pw390]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt98 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def pw391 := cornerPower qLo qHi (2279/4000:ℚ) (4099858148934,4099858148962) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (1721/4000:ℚ) (2627007595185,2627007595211) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (3721/4000:ℚ) (8917264901060,8917264901070) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw391,pw392,pw393,pw393]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 true check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw394 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (987/2000:ℚ) (3264913242264,3264913242292) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (513/2000:ℚ) (1157245869552,1157245869572) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (2513/2000:ℚ) (14360475909640,14360475909678) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1013/2000:ℚ) (3402275719628,3402275719656) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw24,pw394,![pw395,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (8673/16000:ℚ) (3788595285324,3788595285352) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (5327/16000:ℚ) (1749696862049,1749696862073) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (19327/16000:ℚ) (13490790521585,13490790521615) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (9327/16000:ℚ) (4251279412945,4251279412973) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw22,pw394,![pw399,pw400,pw401,pw402]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt105 pt95 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw403 := cornerPower qLo qHi (189/320:ℚ) (4340480601588,4340480601615) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (131/320:ℚ) (2427877850951,2427877850977) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (371/320:ℚ) (12641322841930,12641322841953) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (211/320:ℚ) (5168110114698,5168110114724) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw13,pw394,![pw403,pw404,pw405,pw406]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt106 pt96 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def pw407 := cornerPower qLo qHi (5669/8000:ℚ) (5793162546131,5793162546156) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (4331/8000:ℚ) (3780982223041,3780982223068) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (10331/8000:ℚ) (14997326599382,14997326599426) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw407,pw408,pw409,pw408]⟩

private def pw410 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw410.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw410 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt57 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw411 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (4253/8000:ℚ) (3673625168644,3673625168672) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (2747/8000:ℚ) (1837429793744,1837429793768) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (8747/8000:ℚ) (11519871437106,11519871437120) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (5747/8000:ℚ) (5920004744753,5920004744777) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw13,pw411,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower qLo qHi (9283/16000:ℚ) (4219536315263,4219536315291) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (6717/16000:ℚ) (2526718671834,2526718671860) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (16717/16000:ℚ) (10719513766784,10719513766792) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (12717/16000:ℚ) (6949015357523,6949015357543) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw346,pw411,![pw416,pw417,pw418,pw419]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_leaf box_11011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt109 pt102 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def pw420 := cornerPower qLo qHi (10227/16000:ℚ) (4919580846212,4919580846238) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (7773/16000:ℚ) (3184671365442,3184671365470) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (17773/16000:ℚ) (11812420273298,11812420273314) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (11773/16000:ℚ) (6149374560780,6149374560803) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw346,pw394,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw424.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw424 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_leaf box_11011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt107 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def pw425 := cornerPower qLo qHi (503/800:ℚ) (4792864861086,4792864861112) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (397/800:ℚ) (3293796280955,3293796280983) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (797/800:ℚ) (9940629129873,9940629129876) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (697/800:ℚ) (8037640332112,8037640332126) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw3,pw411,![pw425,pw426,pw427,pw428]⟩

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_leaf box_11011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt110 pt104 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half true true

private def pw429 := cornerPower qLo qHi (2751/4000:ℚ) (5525016708697,5525016708722) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (2249/4000:ℚ) (4014648973051,4014648973079) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (4249/4000:ℚ) (11004451458221,11004451458231) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (3249/4000:ℚ) (7192197302027,7192197302046) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw3,pw394,![pw429,pw430,pw431,pw432]⟩

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_leaf box_11011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw433 := cornerPower qLo qHi (2423/3200:ℚ) (6434902567915,6434902567938) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1977/3200:ℚ) (4661392767031,4661392767058) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (3977/3200:ℚ) (14113325435507,14113325435543) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw346,pw0,![pw433,pw434,pw435,pw434]⟩

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_leaf box_1101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt108 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw436 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (11171/16000:ℚ) (5658503391809,5658503391834) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (8829/16000:ℚ) (3897169224163,3897169224191) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (18829/16000:ℚ) (12943996173650,12943996173675) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (10829/16000:ℚ) (5386401537682,5386401537708) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw346,pw436,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (2987/4000:ℚ) (6294880607194,6294880607216) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (2513/4000:ℚ) (4786825303222,4786825303249) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (4513/4000:ℚ) (12107667955286,12107667955304) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (3013/4000:ℚ) (6381946396670,6381946396693) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw3,pw436,![pw441,pw442,pw443,pw444]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw410.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw410 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_leaf box_11011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt115 pt113 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw445 := cornerPower qLo qHi (3223/4000:ℚ) (7101188080072,7101188080091) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (2777/4000:ℚ) (5608008021890,5608008021915) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (4777/4000:ℚ) (13249304464942,13249304464971) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw445,pw446,pw447,pw446]⟩

private def pw448 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw448.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw448 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_leaf box_11011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt114 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw449 := cornerPower qLo qHi (3447/8000:ℚ) (2633058549879,2633058549905) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (2553/8000:ℚ) (1636049777746,1636049777769) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (4553/8000:ℚ) (4092732176769,4092732176797) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (10553/8000:ℚ) (15511318730574,15511318730623) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw394,pw24,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (3919/8000:ℚ) (3226983797255,3226983797283) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (3081/8000:ℚ) (2203912012710,2203912012735) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (5081/8000:ℚ) (4870115231908,4870115231935) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (10081/8000:ℚ) (14426196204434,14426196204473) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw394,pw22,![pw453,pw454,pw455,pw456]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt97 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw457 := cornerPower qLo qHi (4391/8000:ℚ) (3864338732979,3864338733007) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (3609/8000:ℚ) (2831871496959,2831871496986) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (5609/8000:ℚ) (5696283236314,5696283236339) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (9609/8000:ℚ) (13370397612765,13370397612794) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw394,pw13,![pw457,pw458,pw459,pw460]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt98 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw461 := cornerPower qLo qHi (323/500:ℚ) (5002944178452,5002944178478) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (151/250:ℚ) (4497298962276,4497298962303) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (677/500:ℚ) (16166300506028,16166300506083) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw461,pw462,pw462,pw463]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt120 pt79 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw464 := cornerPower qLo qHi (4863/8000:ℚ) (4543115150942,4543115150969) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (4137/8000:ℚ) (3516087394559,3516087394586) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (6137/8000:ℚ) (6569270476829,6569270476851) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (9137/8000:ℚ) (12344512730231,12344512730251) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw394,pw346,![pw464,pw465,pw466,pw467]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt103 pt120 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw468 := cornerPower qLo qHi (8949/16000:ℚ) (3981455678893,3981455678921) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (7051/16000:ℚ) (2728729933967,2728729933994) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (13051/16000:ℚ) (7240499900571,7240499900590) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (17051/16000:ℚ) (11060946981172,11060946981182) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw411,pw346,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (9893/16000:ℚ) (4667373449976,4667373450003) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (8107/16000:ℚ) (3404272164567,3404272164595) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (14107/16000:ℚ) (8190790620695,8190790620709) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (16107/16000:ℚ) (10106201497503,10106201497507) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw411,pw3,![pw472,pw473,pw474,pw475]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt104 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw476 := cornerPower qLo qHi (1067/1600:ℚ) (5261590327573,5261590327599) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (933/1600:ℚ) (4253446911277,4253446911305) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (1333/1600:ℚ) (7487357804719,7487357804736) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (1733/1600:ℚ) (11349173856668,11349173856680) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw394,pw3,![pw476,pw477,pw478,pw479]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt124 pt122 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw480 := cornerPower qLo qHi (141/200:ℚ) (5746262258369,5746262258394) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (67/100:ℚ) (5300722688362,5300722688387) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (259/200:ℚ) (15064106344487,15064106344531) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw346,![pw480,pw481,pw481,pw482]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt122 pt121 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw483 := cornerPower qLo qHi (191/250:ℚ) (6526905987855,6526905987877) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (92/125:ℚ) (6151858359590,6151858359613) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (309/250:ℚ) (13990905574377,13990905574412) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw483,pw484,pw484,pw485]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half false false

private def box_111100 : RayRectangle := box_11110.half true false

private def box_1111000 : RayRectangle := box_111100.half false false

private def box_11110000 : RayRectangle := box_1111000.half true false

private def pw486 := cornerPower qLo qHi (10837/16000:ℚ) (5392709849753,5392709849779) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (9163/16000:ℚ) (4133411454061,4133411454088) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (15163/16000:ℚ) (9183646142552,9183646142561) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw411,pw411,![pw486,pw487,pw488,pw488]⟩

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_leaf box_11110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt112 pt124 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11110001 : RayRectangle := box_1111000.half true true

private def pw489 := cornerPower qLo qHi (11781/16000:ℚ) (6155998846854,6155998846877) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (10219/16000:ℚ) (4913482817855,4913482817882) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (16219/16000:ℚ) (10217808596541,10217808596545) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (14219/16000:ℚ) (8294098721431,8294098721445) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw411,pw394,![pw489,pw490,pw491,pw492]⟩

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_leaf box_11110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt113 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def pw493 := cornerPower qLo qHi (5807/8000:ℚ) (6018263967755,6018263967779) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (5193/8000:ℚ) (5041356961813,5041356961839) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (7193/8000:ℚ) (8449024080803,8449024080815) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (8193/8000:ℚ) (10385061334627,10385061334633) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw394,pw411,![pw493,pw494,pw495,pw496]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_leaf box_11110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt128 pt125 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def box_1111001100 : RayRectangle := box_111100110.half true false

private def pw497 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (11309/16000:ℚ) (5769694814204,5769694814229) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (9691/16000:ℚ) (4517230104927,4517230104954) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (15691/16000:ℚ) (9695637764552,9695637764557) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (14691/16000:ℚ) (8734692512963,8734692512974) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw411,pw497,![pw498,pw499,pw500,pw501]⟩

private def pw502 := cornerPower qLo qHi (22451/32000:ℚ) (5702320516092,5702320516116) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (19549/32000:ℚ) (4579074575201,4579074575228) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (29549/32000:ℚ) (8813509990479,8813509990489) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (31549/32000:ℚ) (9777541962232,9777541962236) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw497,pw411,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (4679/6400:ℚ) (6086987624362,6086987624385) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (4121/6400:ℚ) (4977268325444,4977268325470) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (6121/6400:ℚ) (9317919167343,9317919167350) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw497,pw497,![pw506,pw507,pw508,pw508]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw424.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw424 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111001100 : CornerCheck form profiles criticalQ box_1111001100 :=
  cornerCheck_leaf box_1111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111001101 : RayRectangle := box_111100110.half true true

private def pw509 := cornerPower qLo qHi (24339/32000:ℚ) (6480844022405,6480844022427) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (21661/32000:ℚ) (5387584138613,5387584138639) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (31661/32000:ℚ) (9832614055676,9832614055680) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (29661/32000:ℚ) (8866515872532,8866515872543) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw497,pw394,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw513.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw513 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111001101 : CornerCheck form profiles criticalQ box_1111001101 :=
  cornerCheck_leaf box_1111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt129 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_split box_111100110 true check_1111001100 check_1111001101

private def box_111100111 : RayRectangle := box_11110011.half false true

private def box_1111001110 : RayRectangle := box_111100111.half true false

private def pw514 := cornerPower qLo qHi (6043/8000:ℚ) (6410505856961,6410505856983) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (5457/8000:ℚ) (5453566551704,5453566551729) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (7457/8000:ℚ) (8945769053523,8945769053533) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (7957/8000:ℚ) (9914942294160,9914942294163) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw394,pw497,![pw514,pw515,pw516,pw517]⟩

private theorem check_1111001110 : CornerCheck form profiles criticalQ box_1111001110 :=
  cornerCheck_leaf box_1111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt133 pt130 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111001111 : RayRectangle := box_111100111.half true true

private def pw518 := cornerPower qLo qHi (6279/8000:ℚ) (6811813221203,6811813221224) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (5721/8000:ℚ) (5877611389428,5877611389452) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (7721/8000:ℚ) (9452910137442,9452910137448) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw394,pw394,![pw518,pw519,pw520,pw520]⟩

private theorem check_1111001111 : CornerCheck form profiles criticalQ box_1111001111 :=
  cornerCheck_leaf box_1111001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt134 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_split box_111100111 true check_1111001110 check_1111001111

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 false check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 true check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 false check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half true true

private def box_1111010 : RayRectangle := box_111101.half false false

private def box_11110100 : RayRectangle := box_1111010.half true false

private def pw521 := cornerPower qLo qHi (509/640:ℚ) (6955945265569,6955945265589) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (451/640:ℚ) (5742225720532,5742225720556) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (691/640:ℚ) (11292138538124,11292138538136) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (531/640:ℚ) (7438452563889,7438452563907) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw411,pw436,![pw521,pw522,pw523,pw524]⟩

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_leaf box_11110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt116 pt129 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11110101 : RayRectangle := box_1111010.half true true

private def pw525 := cornerPower qLo qHi (13669/16000:ℚ) (7791393348772,7791393348788) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (12331/16000:ℚ) (6617689272579,6617689272600) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (18331/16000:ℚ) (12405597091294,12405597091315) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw411,pw0,![pw525,pw526,pw527,pw526]⟩

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_leaf box_11110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 true check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half false true

private def box_11110110 : RayRectangle := box_1111011.half true false

private def box_111101100 : RayRectangle := box_11110110.half false false

private def pw528 := cornerPower qLo qHi (26227/32000:ℚ) (7295533921516,7295533921534) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (23773/32000:ℚ) (6243602544985,6243602545008) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (33773/32000:ℚ) (10892292255687,10892292255696) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (27773/32000:ℚ) (7988803156853,7988803156868) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw497,pw436,![pw528,pw529,pw530,pw531]⟩

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_leaf box_111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt137 pt134 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111101101 : RayRectangle := box_11110110.half false true

private def box_1111011010 : RayRectangle := box_111101101.half true false

private def pw532 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (25283/32000:ℚ) (6883740018093,6883740018113) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (22717/32000:ℚ) (5809773006283,5809773006307) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (32717/32000:ℚ) (10357450818761,10357450818767) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (28717/32000:ℚ) (8423439681159,8423439681172) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw497,pw532,![pw533,pw534,pw535,pw536]⟩

private def pw537 := cornerPower qLo qHi (1303/1600:ℚ) (7222043008796,7222043008814) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (1197/1600:ℚ) (6313261547403,6313261547426) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (1597/1600:ℚ) (9970298254787,9970298254790) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (1497/1600:ℚ) (8999066574197,8999066574206) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw394,pw532,![pw537,pw538,pw539,pw540]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw410.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw410 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111011010 : CornerCheck form profiles criticalQ box_1111011010 :=
  cornerCheck_leaf box_1111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt140 pt136 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111011011 : RayRectangle := box_111101101.half true true

private def pw541 := cornerPower qLo qHi (6751/8000:ℚ) (7641059584497,7641059584513) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (6249/8000:ℚ) (6760301652819,6760301652840) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (8249/8000:ℚ) (10497791374523,10497791374529) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (7249/8000:ℚ) (8553517812774,8553517812786) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw394,pw436,![pw541,pw542,pw543,pw544]⟩

private def pw545 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw545.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw545 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111011011 : CornerCheck form profiles criticalQ box_1111011011 :=
  cornerCheck_leaf box_1111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt139 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_split box_111101101 true check_1111011010 check_1111011011

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 false check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half true true

private def box_111101110 : RayRectangle := box_11110111.half true false

private def pw546 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (13197/16000:ℚ) (7369299080468,7369299080486) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (11803/16000:ℚ) (6174229201808,6174229201831) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (17803/16000:ℚ) (11844038150008,11844038150025) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (12803/16000:ℚ) (7023645350412,7023645350431) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw411,pw546,![pw547,pw548,pw549,pw550]⟩

private def pw551 := cornerPower qLo qHi (6987/8000:ℚ) (8068734096304,8068734096319) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (6513/8000:ℚ) (7218529381922,7218529381941) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (8513/8000:ℚ) (11035253962125,11035253962135) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (7013/8000:ℚ) (8116374910771,8116374910786) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw394,pw546,![pw551,pw552,pw553,pw554]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw448.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw448 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_leaf box_111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt143 pt142 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111101111 : RayRectangle := box_11110111.half true true

private def pw555 := cornerPower qLo qHi (7223/8000:ℚ) (8504943916108,8504943916120) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (6777/8000:ℚ) (7687754165606,7687754165622) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (8777/8000:ℚ) (11582556488203,11582556488217) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw394,pw0,![pw555,pw556,pw557,pw556]⟩

private def pw558 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw558.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw558 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt138 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 true check_111101110 check_111101111

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 true check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 false check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 true check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half false true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw559 := cornerPower qLo qHi (11447/16000:ℚ) (5881682786137,5881682786161) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (10553/16000:ℚ) (5170439576871,5170439576896) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (12553/16000:ℚ) (6807515080107,6807515080128) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (18553/16000:ℚ) (12644563322315,12644563322337) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw436,pw3,![pw559,pw560,pw561,pw562]⟩

private def pw563 := cornerPower qLo qHi (12391/16000:ℚ) (6668798054211,6668798054232) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (11609/16000:ℚ) (6014157922661,6014157922685) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (13609/16000:ℚ) (7737256825142,7737256825158) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (17609/16000:ℚ) (11640128001673,11640128001688) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw436,pw411,![pw563,pw564,pw565,pw566]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt130 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw567 := cornerPower qLo qHi (823/1000:ℚ) (7343649004750,7343649004768) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (401/500:ℚ) (7048877563985,7048877564004) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (1177/1000:ℚ) (12947265073417,12947265073442) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw0,pw411,![pw567,pw568,pw568,pw569]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt147 pt127 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw570 := cornerPower qLo qHi (12863/16000:ℚ) (7075886840893,7075886840913) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (12137/16000:ℚ) (6453433223118,6453433223140) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (14137/16000:ℚ) (8218415562286,8218415562300) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (17137/16000:ℚ) (11149499240486,11149499240497) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw436,pw497,![pw570,pw571,pw572,pw573]⟩

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt135 pt147 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def box_1111101010 : RayRectangle := box_111110101.half false false

private def pw574 := cornerPower qLo qHi (24949/32000:ℚ) (6740165641844,6740165641865) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (23051/32000:ℚ) (5945739986387,5945739986411) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (29051/32000:ℚ) (8579247183406,8579247183417) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (33051/32000:ℚ) (10525539263875,10525539263881) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw532,pw497,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (25893/32000:ℚ) (7148827070360,7148827070379) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (24107/32000:ℚ) (6383205380316,6383205380338) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (30107/32000:ℚ) (9078753765728,9078753765737) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (32107/32000:ℚ) (10053048990075,10053048990078) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw532,pw394,![pw578,pw579,pw580,pw581]⟩

private theorem check_1111101010 : CornerCheck form profiles criticalQ box_1111101010 :=
  cornerCheck_leaf box_1111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt136 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1111101011 : RayRectangle := box_111110101.half false true

private def pw582 := cornerPower qLo qHi (2667/3200:ℚ) (7491809598870,7491809598887) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (2533/3200:ℚ) (6904033132786,6904033132806) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (2933/3200:ℚ) (8710203928358,8710203928369) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (3333/3200:ℚ) (10666712588960,10666712588967) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw436,pw394,![pw582,pw583,pw584,pw585]⟩

private theorem check_1111101011 : CornerCheck form profiles criticalQ box_1111101011 :=
  cornerCheck_leaf box_1111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt151 pt149 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_split box_111110101 false check_1111101010 check_1111101011

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw586 := cornerPower qLo qHi (441/500:ℚ) (8195392393471,8195392393485) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (217/250:ℚ) (7990170926282,7990170926298) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (559/500:ℚ) (11933791396976,11933791396994) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw0,pw394,![pw586,pw587,pw587,pw588]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_leaf box_11111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt152 pt148 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def box_1111110000 : RayRectangle := box_111111000.half true false

private def pw589 := cornerPower qLo qHi (26837/32000:ℚ) (7566298770865,7566298770882) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (25163/32000:ℚ) (6832027892324,6832027892345) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (31163/32000:ℚ) (9588616353809,9588616353815) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw532,pw532,![pw589,pw590,pw591,pw591]⟩

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_leaf box_1111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt141 pt151 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111110001 : RayRectangle := box_111111000.half true true

private def pw592 := cornerPower qLo qHi (27781/32000:ℚ) (7992450734038,7992450734053) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (26219/32000:ℚ) (7292007138876,7292007138895) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (32219/32000:ℚ) (10108687788796,10108687788800) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (30219/32000:ℚ) (9132341797137,9132341797145) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw532,pw436,![pw592,pw593,pw594,pw595]⟩

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_leaf box_1111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt142 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 true check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half false true

private def box_1111110010 : RayRectangle := box_111111001.half true false

private def pw596 := cornerPower qLo qHi (13807/16000:ℚ) (7916435143638,7916435143654) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (13193/16000:ℚ) (7365759176791,7365759176809) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (15193/16000:ℚ) (9212461328493,9212461328501) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (16193/16000:ℚ) (10191859495891,10191859495896) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw436,pw532,![pw596,pw597,pw598,pw599]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_leaf box_1111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt154 pt152 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half true true

private def box_11111100110 : RayRectangle := box_1111110011.half false false

private def pw600 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (54451/64000:ℚ) (7740636275386,7740636275403) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (51549/64000:ℚ) (7097041629299,7097041629318) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (61549/64000:ℚ) (9399844390949,9399844390955) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (63549/64000:ℚ) (9888540101328,9888540101332) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw600,pw532,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower qLo qHi (56339/64000:ℚ) (8170324302110,8170324302124) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (53661/64000:ℚ) (7563394406492,7563394406509) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (63661/64000:ℚ) (9916176676838,9916176676842) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (61661/64000:ℚ) (9426969263092,9426969263099) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw600,pw436,![pw605,pw606,pw607,pw608]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (27/32:ℚ) pw545.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw545 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_leaf box_11111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111100111 : RayRectangle := box_1111110011.half false true

private def box_111111001110 : RayRectangle := box_11111100111.half true false

private def pw609 := cornerPower qLo qHi (11079/12800:ℚ) (7954409425556,7954409425571) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (10521/12800:ℚ) (7328848917980,7328848917998) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (12521/12800:ℚ) (9656736845289,9656736845294) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw600,pw600,![pw609,pw610,pw611,pw611]⟩

private def pw612 := cornerPower qLo qHi (14043/16000:ℚ) (8131972234322,8131972234337) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (13457/16000:ℚ) (7600735618617,7600735618634) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (15457/16000:ℚ) (9467467931955,9467467931961) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (15957/16000:ℚ) (9957437627451,9957437627454) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw436,pw600,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (27/32:ℚ) (7/8:ℚ) pw616.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw616 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001110 : CornerCheck form profiles criticalQ box_111111001110 :=
  cornerCheck_leaf box_111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt159 pt156 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111111001111 : RayRectangle := box_11111100111.half true true

private def pw617 := cornerPower qLo qHi (14279/16000:ℚ) (8349638704770,8349638704784) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (13721/16000:ℚ) (7838424263332,7838424263348) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (15721/16000:ℚ) (9725035151690,9725035151695) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw436,pw436,![pw617,pw618,pw619,pw619]⟩

private theorem check_111111001111 : CornerCheck form profiles criticalQ box_111111001111 :=
  cornerCheck_leaf box_111111001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt158 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_split box_11111100111 true check_111111001110 check_111111001111

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 false check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 true check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def box_1111110100 : RayRectangle := box_111111010.half true false

private def pw620 := cornerPower qLo qHi (1149/1280:ℚ) (8427159268525,8427159268538) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (1091/1280:ℚ) (7762954303186,7762954303202) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (1331/1280:ℚ) (10638827806979,10638827806986) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (1171/1280:ℚ) (8684330163989,8684330164001) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw532,pw546,![pw620,pw621,pw622,pw623]⟩

private theorem check_1111110100 : CornerCheck form profiles criticalQ box_1111110100 :=
  cornerCheck_leaf box_1111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt144 pt155 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111110101 : RayRectangle := box_111111010.half true true

private def pw624 := cornerPower qLo qHi (29669/32000:ℚ) (8870306494218,8870306494228) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (28331/32000:ℚ) (8244691040011,8244691040024) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (34331/32000:ℚ) (11178902505961,11178902505972) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw532,pw0,![pw624,pw625,pw626,pw625]⟩

private theorem check_1111110101 : CornerCheck form profiles criticalQ box_1111110101 :=
  cornerCheck_leaf box_1111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt145 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_split box_111111010 true check_1111110100 check_1111110101

private def box_111111011 : RayRectangle := box_11111101.half false true

private def box_1111110110 : RayRectangle := box_111111011.half true false

private def box_11111101100 : RayRectangle := box_1111110110.half false false

private def pw627 := cornerPower qLo qHi (58227/64000:ℚ) (8608519710187,8608519710198) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (55773/64000:ℚ) (8040610614633,8040610614648) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (65773/64000:ℚ) (10442628381972,10442628381978) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (59773/64000:ℚ) (8973592914168,8973592914177) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw600,pw546,![pw627,pw628,pw629,pw630]⟩

private theorem check_11111101100 : CornerCheck form profiles criticalQ box_11111101100 :=
  cornerCheck_leaf box_11111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt162 pt158 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111101101 : RayRectangle := box_1111110110.half false true

private def box_111111011010 : RayRectangle := box_11111101101.half true false

private def pw631 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (57283/64000:ℚ) (8388365936302,8388365936315) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (54717/64000:ℚ) (7800655598247,7800655598263) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (64717/64000:ℚ) (10178146260960,10178146260964) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (60717/64000:ℚ) (9199250232706,9199250232714) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw600,pw631,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower qLo qHi (2903/3200:ℚ) (8569419876005,8569419876017) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (2797/3200:ℚ) (8078803327403,8078803327418) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (3197/3200:ℚ) (9985145051444,9985145051448) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (3097/3200:ℚ) (9494664596178,9494664596185) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw436,pw631,![pw636,pw637,pw638,pw639]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (29/32:ℚ) pw448.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw448 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111011010 : CornerCheck form profiles criticalQ box_111111011010 :=
  cornerCheck_leaf box_111111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt165 pt161 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111011011 : RayRectangle := box_11111101101.half true true

private def pw640 := cornerPower qLo qHi (14751/16000:ℚ) (8791301408430,8791301408441) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (14249/16000:ℚ) (8321851612522,8321851612535) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (16249/16000:ℚ) (10247780116228,10247780116232) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (15249/16000:ℚ) (9266338757486,9266338757494) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw436,pw546,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (15/16:ℚ) pw644.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw644 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111011011 : CornerCheck form profiles criticalQ box_111111011011 :=
  cornerCheck_leaf box_111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt164 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11111101101 : CornerCheck form profiles criticalQ box_11111101101 :=
  cornerCheck_split box_11111101101 true check_111111011010 check_111111011011

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_split box_1111110110 false check_11111101100 check_11111101101

private def box_1111110111 : RayRectangle := box_111111011.half true true

private def box_11111101110 : RayRectangle := box_1111110111.half true false

private def pw645 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (29197/32000:ℚ) (8647685198156,8647685198167) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (27803/32000:ℚ) (8002484739513,8002484739528) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (33803/32000:ℚ) (10907631455182,10907631455191) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (28803/32000:ℚ) (8463456993973,8463456993986) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw532,pw645,![pw646,pw647,pw648,pw649]⟩

private def pw650 := cornerPower qLo qHi (14987/16000:ℚ) (9015269288658,9015269288668) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (14513/16000:ℚ) (8567548479274,8567548479286) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (16513/16000:ℚ) (10512923235708,10512923235714) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (15013/16000:ℚ) (9040070711195,9040070711204) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw436,pw645,![pw650,pw651,pw652,pw653]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (31/32:ℚ) pw558.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw558 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101110 : CornerCheck form profiles criticalQ box_11111101110 :=
  cornerCheck_leaf box_11111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt168 pt167 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111101111 : RayRectangle := box_1111110111.half true true

private def pw654 := cornerPower qLo qHi (15223/16000:ℚ) (9241309817039,9241309817047) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (14777/16000:ℚ) (8815873822446,8815873822457) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (16777/16000:ℚ) (10780557688505,10780557688514) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw436,pw0,![pw654,pw655,pw656,pw655]⟩

private def pw657 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (1:ℚ) pw657.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw657 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101111 : CornerCheck form profiles criticalQ box_11111101111 :=
  cornerCheck_leaf box_11111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt163 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1111110111 : CornerCheck form profiles criticalQ box_1111110111 :=
  cornerCheck_split box_1111110111 true check_11111101110 check_11111101111

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_split box_111111011 true check_1111110110 check_1111110111

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw658 := cornerPower qLo qHi (27447/32000:ℚ) (7840687996036,7840687996052) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (26553/32000:ℚ) (7439784773833,7439784773851) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (28553/32000:ℚ) (8347321808184,8347321808197) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (34553/32000:ℚ) (11293692639774,11293692639786) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw546,pw394,![pw658,pw659,pw660,pw661]⟩

private def pw662 := cornerPower qLo qHi (28391/32000:ℚ) (8272382864696,8272382864709) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (27609/32000:ℚ) (7914163363321,7914163363336) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (29609/32000:ℚ) (8841891411062,8841891411072) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (33609/32000:ℚ) (10808578887948,10808578887957) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw546,pw532,![pw662,pw663,pw664,pw665]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt156 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw666 := cornerPower qLo qHi (1823/2000:ℚ) (8634075376646,8634075376658) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (901/1000:ℚ) (8476966980375,8476966980387) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (2177/2000:ℚ) (11438568725465,11438568725479) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw0,pw532,![pw666,pw667,pw667,pw668]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt172 pt153 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def box_11111110100 : RayRectangle := box_1111111010.half true false

private def pw669 := cornerPower qLo qHi (28863/32000:ℚ) (8491417482566,8491417482578) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (28137/32000:ℚ) (8155388934696,8155388934710) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (30137/32000:ℚ) (9093096288122,9093096288131) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (33137/32000:ℚ) (10568981029541,10568981029548) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw546,pw600,![pw669,pw670,pw671,pw672]⟩

private theorem check_11111110100 : CornerCheck form profiles criticalQ box_11111110100 :=
  cornerCheck_leaf box_11111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt160 pt172 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111110101 : RayRectangle := box_1111111010.half true true

private def box_111111101010 : RayRectangle := box_11111110101.half false false

private def pw673 := cornerPower qLo qHi (56949/64000:ℚ) (8310977654075,8310977654089) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (55051/64000:ℚ) (7876260213287,7876260213303) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (61051/64000:ℚ) (9279585314265,9279585314273) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (65051/64000:ℚ) (10261527887914,10261527887918) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw631,pw600,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (57893/64000:ℚ) (8530385773921,8530385773933) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (56107/64000:ℚ) (8117062794936,8117062794950) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (62107/64000:ℚ) (9535270211953,9535270211959) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (64107/64000:ℚ) (10026511546414,10026511546417) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw631,pw436,![pw677,pw678,pw679,pw680]⟩

private theorem check_111111101010 : CornerCheck form profiles criticalQ box_111111101010 :=
  cornerCheck_leaf box_111111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt161 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111111101011 : RayRectangle := box_11111110101.half false true

private def pw681 := cornerPower qLo qHi (5867/6400:ℚ) (8712557497216,8712557497227) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (5733/6400:ℚ) (8399277139895,8399277139907) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (6133/6400:ℚ) (9346888979679,9346888979686) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (6533/6400:ℚ) (10331371288737,10331371288743) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw546,pw436,![pw681,pw682,pw683,pw684]⟩

private theorem check_111111101011 : CornerCheck form profiles criticalQ box_111111101011 :=
  cornerCheck_leaf box_111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt176 pt174 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11111110101 : CornerCheck form profiles criticalQ box_11111110101 :=
  cornerCheck_split box_11111110101 false check_111111101010 check_111111101011

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_split box_1111111010 true check_11111110100 check_11111110101

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def pw685 := cornerPower qLo qHi (941/1000:ℚ) (9081143605833,9081143605841) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (467/500:ℚ) (8974306765759,8974306765768) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (1059/1000:ℚ) (10951135767426,10951135767435) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw436,![pw685,pw686,pw686,pw687]⟩

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_leaf box_1111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt177 pt173 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def box_11111111000 : RayRectangle := box_1111111100.half false false

private def box_111111110000 : RayRectangle := box_11111111000.half true false

private def pw688 := cornerPower qLo qHi (58837/64000:ℚ) (8751896767613,8751896767624) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (57163/64000:ℚ) (8360531297084,8360531297097) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (63163/64000:ℚ) (9793510945155,9793510945160) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw631,pw631,![pw688,pw689,pw690,pw690]⟩

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_leaf box_111111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt166 pt176 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111110001 : RayRectangle := box_11111111000.half true true

private def pw691 := cornerPower qLo qHi (59781/64000:ℚ) (8975496564982,8975496564992) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (58219/64000:ℚ) (8606645166401,8606645166413) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (64219/64000:ℚ) (10054289690587,10054289690591) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (62219/64000:ℚ) (9562538534046,9562538534052) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw631,pw546,![pw691,pw692,pw693,pw694]⟩

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_leaf box_111111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt166 pt167 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 true check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half false true

private def box_111111110010 : RayRectangle := box_11111111001.half true false

private def pw695 := cornerPower qLo qHi (29807/32000:ℚ) (8935788781302,8935788781312) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (29193/32000:ℚ) (8645807511060,8645807511071) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (31193/32000:ℚ) (9603250897251,9603250897257) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (32193/32000:ℚ) (10095761539193,10095761539196) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw546,pw631,![pw695,pw696,pw697,pw698]⟩

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_leaf box_111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt179 pt177 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half true true

private def box_1111111100110 : RayRectangle := box_111111110011.half false false

private def pw699 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (118451/128000:ℚ) (8843666367845,8843666367855) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (115549/128000:ℚ) (8502727835442,8502727835454) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (125549/128000:ℚ) (9698208724479,9698208724484) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (127549/128000:ℚ) (9944212415617,9944212415620) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw699,pw631,![pw700,pw701,pw702,pw703]⟩

private def pw704 := cornerPower qLo qHi (120339/128000:ℚ) (9068121792657,9068121792666) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (117661/128000:ℚ) (8750364375245,8750364375255) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (127661/128000:ℚ) (9958055786646,9958055786649) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (125661/128000:ℚ) (9711924758991,9711924758996) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw699,pw546,![pw704,pw705,pw706,pw707]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (59/64:ℚ) pw644.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw644 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_leaf box_1111111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt180 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111100111 : RayRectangle := box_111111110011.half false true

private def box_11111111001110 : RayRectangle := box_1111111100111.half true false

private def pw708 := cornerPower qLo qHi (23879/25600:ℚ) (8955634550935,8955634550944) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (23321/25600:ℚ) (8626218136422,8626218136433) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (25321/25600:ℚ) (9827815297643,9827815297647) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw699,pw699,![pw708,pw709,pw710,pw710]⟩

private def pw711 := cornerPower qLo qHi (30043/32000:ℚ) (9048184321895,9048184321904) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (29457/32000:ℚ) (8770057257328,8770057257339) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (31457/32000:ℚ) (9732389629763,9732389629768) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (31957/32000:ℚ) (9978710438502,9978710438505) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw546,pw699,![pw711,pw712,pw713,pw714]⟩

private def pw715 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (59/64:ℚ) (15/16:ℚ) pw715.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw715 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001110 : CornerCheck form profiles criticalQ box_11111111001110 :=
  cornerCheck_leaf box_11111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt184 pt181 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111111001111 : RayRectangle := box_1111111100111.half true true

private def pw716 := cornerPower qLo qHi (30279/32000:ℚ) (9161097525552,9161097525560) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (29721/32000:ℚ) (8894960107047,8894960107057) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (31721/32000:ℚ) (9862163899878,9862163899882) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw716,pw717,pw718,pw718]⟩

private theorem check_11111111001111 : CornerCheck form profiles criticalQ box_11111111001111 :=
  cornerCheck_leaf box_11111111001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt184 pt183 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_split box_1111111100111 true check_11111111001110 check_11111111001111

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 false check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 true check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 false check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def box_11111111010 : RayRectangle := box_1111111101.half false false

private def box_111111110100 : RayRectangle := box_11111111010.half true false

private def pw719 := cornerPower qLo qHi (2429/2560:ℚ) (9201171411754,9201171411762) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (2371/2560:ℚ) (8855384379994,8855384380004) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (2611/2560:ℚ) (10317589041746,10317589041752) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (2451/2560:ℚ) (9333607029133,9333607029141) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw631,pw645,![pw719,pw720,pw721,pw722]⟩

private theorem check_111111110100 : CornerCheck form profiles criticalQ box_111111110100 :=
  cornerCheck_leaf box_111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt169 pt180 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111110101 : RayRectangle := box_11111111010.half true true

private def pw723 := cornerPower qLo qHi (61669/64000:ℚ) (9428907857633,9428907857640) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (60331/64000:ℚ) (9106729422464,9106729422473) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (66331/64000:ℚ) (10583391992555,10583391992562) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw631,pw0,![pw723,pw724,pw725,pw724]⟩

private theorem check_111111110101 : CornerCheck form profiles criticalQ box_111111110101 :=
  cornerCheck_leaf box_111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt170 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_split box_11111111010 true check_111111110100 check_111111110101

private def box_11111111011 : RayRectangle := box_1111111101.half false true

private def box_111111110110 : RayRectangle := box_11111111011.half true false

private def box_1111111101100 : RayRectangle := box_111111110110.half false false

private def pw726 := cornerPower qLo qHi (122227/128000:ℚ) (9294646695298,9294646695306) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (119773/128000:ℚ) (9000614898067,9000614898076) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (129773/128000:ℚ) (10220429810945,10220429810950) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (123773/128000:ℚ) (9481669740562,9481669740568) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw699,pw645,![pw726,pw727,pw728,pw729]⟩

private theorem check_1111111101100 : CornerCheck form profiles criticalQ box_1111111101100 :=
  cornerCheck_leaf box_1111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt187 pt183 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111111101101 : RayRectangle := box_111111110110.half false true

private def box_11111111011010 : RayRectangle := box_1111111101101.half true false

private def pw730 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (121283/128000:ℚ) (9181126399162,9181126399171) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (118717/128000:ℚ) (8875164102093,8875164102103) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (128717/128000:ℚ) (10088928009835,10088928009838) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (124717/128000:ℚ) (9596542375678,9596542375684) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw699,pw730,![pw731,pw732,pw733,pw734]⟩

private def pw735 := cornerPower qLo qHi (6103/6400:ℚ) (9274526713839,9274526713847) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (5997/6400:ℚ) (9020513646145,9020513646154) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (6397/6400:ℚ) (9992571506933,9992571506936) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (6297/6400:ℚ) (9746123477964,9746123477969) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw546,pw730,![pw735,pw736,pw737,pw738]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (61/64:ℚ) pw558.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw558 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111011010 : CornerCheck form profiles criticalQ box_11111111011010 :=
  cornerCheck_leaf box_11111111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt190 pt186 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111011011 : RayRectangle := box_1111111101101.half true true

private def pw739 := cornerPower qLo qHi (30751/32000:ℚ) (9388470226734,9388470226741) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (30249/32000:ℚ) (9146715490705,9146715490713) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (32249/32000:ℚ) (10123610276032,10123610276035) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (31249/32000:ℚ) (9630590743856,9630590743862) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw546,pw645,![pw739,pw740,pw741,pw742]⟩

private def pw743 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (31/32:ℚ) pw743.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw743 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111011011 : CornerCheck form profiles criticalQ box_11111111011011 :=
  cornerCheck_leaf box_11111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt189 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1111111101101 : CornerCheck form profiles criticalQ box_1111111101101 :=
  cornerCheck_split box_1111111101101 true check_11111111011010 check_11111111011011

private theorem check_111111110110 : CornerCheck form profiles criticalQ box_111111110110 :=
  cornerCheck_split box_111111110110 false check_1111111101100 check_1111111101101

private def box_111111110111 : RayRectangle := box_11111111011.half true true

private def box_1111111101110 : RayRectangle := box_111111110111.half true false

private def pw744 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (61197/64000:ℚ) (9314782763887,9314782763894) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (59803/64000:ℚ) (8980732373107,8980732373116) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (65803/64000:ℚ) (10450178614862,10450178614868) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (60803/64000:ℚ) (9219910665454,9219910665462) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw631,pw744,![pw745,pw746,pw747,pw748]⟩

private def pw749 := cornerPower qLo qHi (30987/32000:ℚ) (9502926422281,9502926422287) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (30513/32000:ℚ) (9273563286328,9273563286335) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (32513/32000:ℚ) (10255278057534,10255278057538) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (31013/32000:ℚ) (9515567285403,9515567285409) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw546,pw744,![pw749,pw750,pw751,pw752]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (63/64:ℚ) pw657.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw657 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101110 : CornerCheck form profiles criticalQ box_1111111101110 :=
  cornerCheck_leaf box_1111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt187 pt193 pt192 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111101111 : RayRectangle := box_111111110111.half true true

private def pw753 := cornerPower qLo qHi (31223/32000:ℚ) (9617893676261,9617893676267) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (30777/32000:ℚ) (9401054707514,9401054707521) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (32777/32000:ℚ) (10387572726557,10387572726563) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw546,pw0,![pw753,pw754,pw755,pw754]⟩

private def pw756 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (1:ℚ) pw756.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw756 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101111 : CornerCheck form profiles criticalQ box_1111111101111 :=
  cornerCheck_leaf box_1111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt193 pt188 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111111110111 : CornerCheck form profiles criticalQ box_111111110111 :=
  cornerCheck_split box_111111110111 true check_1111111101110 check_1111111101111

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_split box_11111111011 true check_111111110110 check_111111110111

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 false check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw757 := cornerPower qLo qHi (59447/64000:ℚ) (8896146013061,8896146013071) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (58553/64000:ℚ) (8685035435241,8685035435252) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (60553/64000:ℚ) (9159898704141,9159898704150) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (66553/64000:ℚ) (10639587943663,10639587943671) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw645,pw436,![pw757,pw758,pw759,pw760]⟩

private def pw761 := cornerPower qLo qHi (60391/64000:ℚ) (9121088232220,9121088232229) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (59609/64000:ℚ) (8934600927552,8934600927562) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (61609/64000:ℚ) (9414371985032,9414371985039) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (65609/64000:ℚ) (10401389387775,10401389387781) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw645,pw631,![pw761,pw762,pw763,pw764]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_leaf box_111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt181 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw765 := cornerPower qLo qHi (3823/4000:ℚ) (9307787575967,9307787575975) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (1901/2000:ℚ) (9226881411646,9226881411654) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (4177/4000:ℚ) (10710368216362,10710368216370) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw0,pw631,![pw765,pw766,pw766,pw767]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_leaf box_111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt196 pt197 pt178 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def box_111111111010 : RayRectangle := box_11111111101.half false false

private def box_1111111110100 : RayRectangle := box_111111111010.half true false

private def pw768 := cornerPower qLo qHi (60863/64000:ℚ) (9234335048857,9234335048865) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (60137/64000:ℚ) (9060359774157,9060359774166) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (62137/64000:ℚ) (9542571408632,9542571408638) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (65137/64000:ℚ) (10283038034086,10283038034091) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw645,pw699,![pw768,pw769,pw770,pw771]⟩

private theorem check_1111111110100 : CornerCheck form profiles criticalQ box_1111111110100 :=
  cornerCheck_leaf box_1111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt185 pt197 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111110101 : RayRectangle := box_111111111010.half true true

private def box_11111111101010 : RayRectangle := box_1111111110101.half false false

private def pw772 := cornerPower qLo qHi (120949/128000:ℚ) (9141084800155,9141084800163) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (119051/128000:ℚ) (8914772385359,8914772385369) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (125051/128000:ℚ) (9637308038189,9637308038195) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (129051/128000:ℚ) (10130452464105,10130452464109) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw730,pw699,![pw772,pw773,pw774,pw775]⟩

private def pw776 := cornerPower qLo qHi (121893/128000:ℚ) (9254422828643,9254422828650) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (120107/128000:ℚ) (9040428607962,9040428607971) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (126107/128000:ℚ) (9766614897999,9766614898003) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (128107/128000:ℚ) (10013252534929,10013252534932) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw730,pw546,![pw776,pw777,pw778,pw779]⟩

private theorem check_11111111101010 : CornerCheck form profiles criticalQ box_11111111101010 :=
  cornerCheck_leaf box_11111111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt186 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_11111111101011 : RayRectangle := box_1111111110101.half false true

private def pw780 := cornerPower qLo qHi (12267/12800:ℚ) (9348096775356,9348096775363) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (12133/12800:ℚ) (9186766178395,9186766178403) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (12533/12800:ℚ) (9671409656275,9671409656280) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (12933/12800:ℚ) (10165187288723,10165187288727) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw645,pw546,![pw780,pw781,pw782,pw783]⟩

private theorem check_11111111101011 : CornerCheck form profiles criticalQ box_11111111101011 :=
  cornerCheck_leaf box_11111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt200 pt201 pt199 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111111110101 : CornerCheck form profiles criticalQ box_1111111110101 :=
  cornerCheck_split box_1111111110101 false check_11111111101010 check_11111111101011

private theorem check_111111111010 : CornerCheck form profiles criticalQ box_111111111010 :=
  cornerCheck_split box_111111111010 true check_1111111110100 check_1111111110101

private def box_111111111011 : RayRectangle := box_11111111101.half false true

private def pw784 := cornerPower qLo qHi (1941/2000:ℚ) (9536486934832,9536486934838) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (967/1000:ℚ) (9482033992803,9482033992809) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (2059/2000:ℚ) (10471581876311,10471581876317) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw0,pw546,![pw784,pw785,pw785,pw786]⟩

private theorem check_111111111011 : CornerCheck form profiles criticalQ box_111111111011 :=
  cornerCheck_leaf box_111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt197 pt202 pt198 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_split box_11111111101 false check_111111111010 check_111111111011

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def box_111111111100 : RayRectangle := box_11111111110.half true false

private def box_1111111111000 : RayRectangle := box_111111111100.half false false

private def box_11111111110000 : RayRectangle := box_1111111111000.half true false

private def pw787 := cornerPower qLo qHi (122837/128000:ℚ) (9368275474082,9368275474089) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (121163/128000:ℚ) (9166732761743,9166732761752) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (127163/128000:ℚ) (9896556711452,9896556711455) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw730,pw730,![pw787,pw788,pw789,pw789]⟩

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_leaf box_11111111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt191 pt201 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111110001 : RayRectangle := box_1111111111000.half true true

private def pw790 := cornerPower qLo qHi (123781/128000:ℚ) (9482641091346,9482641091353) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (122219/128000:ℚ) (9293682496916,9293682496924) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (128219/128000:ℚ) (10027131284745,10027131284748) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (126219/128000:ℚ) (9780366543509,9780366543514) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw730,pw645,![pw790,pw791,pw792,pw793]⟩

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_leaf box_11111111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt192 pt204 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 true check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half false true

private def box_11111111110010 : RayRectangle := box_1111111111001.half true false

private def pw794 := cornerPower qLo qHi (61807/64000:ℚ) (9462371763409,9462371763416) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (61193/64000:ℚ) (9313817795072,9313817795079) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (63193/64000:ℚ) (9800884488423,9800884488427) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (64193/64000:ℚ) (10047838665035,10047838665038) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw645,pw730,![pw794,pw795,pw796,pw797]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_leaf box_11111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt201 pt204 pt202 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half true true

private def box_111111111100110 : RayRectangle := box_11111111110011.half false false

private def pw798 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (246451/256000:ℚ) (9415280234570,9415280234577) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (243549/256000:ℚ) (9240167265016,9240167265024) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (253549/256000:ℚ) (9848677724024,9848677724028) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (255549/256000:ℚ) (9972091809612,9972091809615) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw798,pw730,![pw799,pw800,pw801,pw802]⟩

private def pw803 := cornerPower qLo qHi (248339/256000:ℚ) (9529856489974,9529856489980) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (245661/256000:ℚ) (9367489775304,9367489775311) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (255661/256000:ℚ) (9979019759862,9979019759865) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (253661/256000:ℚ) (9855573912799,9855573912803) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw798,pw645,![pw803,pw804,pw805,pw806]⟩

private def pw807 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap48Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (123/128:ℚ) pw743.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw743 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_leaf box_111111111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt204 pt205 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_111111111100111 : RayRectangle := box_11111111110011.half false true

private def box_1111111111001110 : RayRectangle := box_111111111100111.half true false

private def pw808 := cornerPower qLo qHi (49479/51200:ℚ) (9472504426443,9472504426449) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (48921/51200:ℚ) (9303748135618,9303748135626) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (50921/51200:ℚ) (9913769683147,9913769683151) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw798,pw798,![pw808,pw809,pw810,pw810]⟩

private def pw811 := cornerPower qLo qHi (62043/64000:ℚ) (9519701220312,9519701220318) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (61457/64000:ℚ) (9377584833069,9377584833076) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (63457/64000:ℚ) (9865859931103,9865859931107) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (63957/64000:ℚ) (9989353126029,9989353126032) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw645,pw798,![pw811,pw812,pw813,pw814]⟩

private def pw815 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (123/128:ℚ) (31/32:ℚ) pw815.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw815 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111001110 : CornerCheck form profiles criticalQ box_1111111111001110 :=
  cornerCheck_leaf box_1111111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt207 pt209 pt206 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1111111111001111 : RayRectangle := box_111111111100111.half true true

private def pw816 := cornerPower qLo qHi (62279/64000:ℚ) (9577158382559,9577158382565) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (61721/64000:ℚ) (9441512307704,9441512307710) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (63721/64000:ℚ) (9930993692081,9930993692085) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw645,pw645,![pw816,pw817,pw818,pw818]⟩

private theorem check_1111111111001111 : CornerCheck form profiles criticalQ box_1111111111001111 :=
  cornerCheck_leaf box_1111111111001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt209 pt208 pt210 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_split box_111111111100111 true check_1111111111001110 check_1111111111001111

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 false check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 true check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 false check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half true true

private def box_1111111111010 : RayRectangle := box_111111111101.half false false

private def box_11111111110100 : RayRectangle := box_1111111111010.half true false

private def pw819 := cornerPower qLo qHi (4989/5120:ℚ) (9597518053102,9597518053108) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (4931/5120:ℚ) (9421275492495,9421275492502) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (5171/5120:ℚ) (10158336449702,10158336449706) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (5011/5120:ℚ) (9664683597304,9664683597309) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw730,pw744,![pw819,pw820,pw821,pw822]⟩

private theorem check_11111111110100 : CornerCheck form profiles criticalQ box_11111111110100 :=
  cornerCheck_leaf box_11111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt194 pt205 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11111111110101 : RayRectangle := box_1111111111010.half true true

private def pw823 := cornerPower qLo qHi (125669/128000:ℚ) (9712904749485,9712904749490) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (124331/128000:ℚ) (9549509455700,9549509455706) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (130331/128000:ℚ) (10290170063273,10290170063278) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw730,pw0,![pw823,pw824,pw825,pw824]⟩

private theorem check_11111111110101 : CornerCheck form profiles criticalQ box_11111111110101 :=
  cornerCheck_leaf box_11111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt195 pt212 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1111111111010 : CornerCheck form profiles criticalQ box_1111111111010 :=
  cornerCheck_split box_1111111111010 true check_11111111110100 check_11111111110101

private def box_1111111111011 : RayRectangle := box_111111111101.half false true

private def box_11111111110110 : RayRectangle := box_1111111111011.half true false

private def box_111111111101100 : RayRectangle := box_11111111110110.half false false

private def pw826 := cornerPower qLo qHi (250227/256000:ℚ) (9644943425239,9644943425244) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (247773/256000:ℚ) (9495454214913,9495454214919) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (257773/256000:ℚ) (10109993182082,10109993182086) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (251773/256000:ℚ) (9739562221293,9739562221298) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw798,pw744,![pw826,pw827,pw828,pw829]⟩

private theorem check_111111111101100 : CornerCheck form profiles criticalQ box_111111111101100 :=
  cornerCheck_leaf box_111111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt205 pt212 pt208 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111101101 : RayRectangle := box_11111111110110.half false true

private def box_1111111111011010 : RayRectangle := box_111111111101101.half true false

private def pw830 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (249283/256000:ℚ) (9587336223200,9587336223205) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (246717/256000:ℚ) (9431391896884,9431391896891) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (256717/256000:ℚ) (10044427682776,10044427682779) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (252717/256000:ℚ) (9797504693520,9797504693524) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw798,pw830,![pw831,pw832,pw833,pw834]⟩

private def pw835 := cornerPower qLo qHi (12503/12800:ℚ) (9634743049079,9634743049084) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (12397/12800:ℚ) (9505599933804,9505599933810) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (12797/12800:ℚ) (9996285498793,9996285498796) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (12697/12800:ℚ) (9872760556827,9872760556831) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw645,pw830,![pw835,pw836,pw837,pw838]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (125/128:ℚ) pw657.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw657 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111011010 : CornerCheck form profiles criticalQ box_1111111111011010 :=
  cornerCheck_leaf box_1111111111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt208 pt215 pt211 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_1111111111011011 : RayRectangle := box_111111111101101.half true true

private def pw839 := cornerPower qLo qHi (62751/64000:ℚ) (9692455019875,9692455019880) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (62249/64000:ℚ) (9569847427917,9569847427923) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (64249/64000:ℚ) (10061735080268,10061735080271) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (63249/64000:ℚ) (9814653914917,9814653914921) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw645,pw744,![pw839,pw840,pw841,pw842]⟩

private def pw843 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (63/64:ℚ) pw843.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw843 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111011011 : CornerCheck form profiles criticalQ box_1111111111011011 :=
  cornerCheck_leaf box_1111111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt215 pt214 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_111111111101101 : CornerCheck form profiles criticalQ box_111111111101101 :=
  cornerCheck_split box_111111111101101 true check_1111111111011010 check_1111111111011011

private theorem check_11111111110110 : CornerCheck form profiles criticalQ box_11111111110110 :=
  cornerCheck_split box_11111111110110 false check_111111111101100 check_111111111101101

private def box_11111111110111 : RayRectangle := box_1111111111011.half true true

private def box_111111111101110 : RayRectangle := box_11111111110111.half true false

private def pw844 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (125197/128000:ℚ) (9655147784408,9655147784413) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (123803/128000:ℚ) (9485312495357,9485312495364) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (129803/128000:ℚ) (10224174833384,10224174833389) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (124803/128000:ℚ) (9607032826338,9607032826344) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw730,pw844,![pw845,pw846,pw847,pw848]⟩

private def pw849 := cornerPower qLo qHi (62987/64000:ℚ) (9750294096016,9750294096021) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (62513/64000:ℚ) (9634254508295,9634254508300) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (64513/64000:ℚ) (10127342167111,10127342167115) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (63013/64000:ℚ) (9756673962028,9756673962033) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw645,pw844,![pw849,pw850,pw851,pw852]⟩

private def gap52Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (127/128:ℚ) pw756.cert.values.hi

private theorem gap52 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentGapBound_rational_separated pw756 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101110 : CornerCheck form profiles criticalQ box_111111111101110 :=
  cornerCheck_leaf box_111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt212 pt218 pt217 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111111101111 : RayRectangle := box_11111111110111.half true true

private def pw853 := cornerPower qLo qHi (63223/64000:ℚ) (9808260079629,9808260079633) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (62777/64000:ℚ) (9698820894875,9698820894880) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (64777/64000:ℚ) (10193106491493,10193106491498) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw645,pw0,![pw853,pw854,pw855,pw854]⟩

private def pw856 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap53Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1:ℚ) pw856.cert.values.hi

private theorem gap53 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentGapBound_rational_separated pw856 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101111 : CornerCheck form profiles criticalQ box_111111111101111 :=
  cornerCheck_leaf box_111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt218 pt213 pt219 pt220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_11111111110111 : CornerCheck form profiles criticalQ box_11111111110111 :=
  cornerCheck_split box_11111111110111 true check_111111111101110 check_111111111101111

private theorem check_1111111111011 : CornerCheck form profiles criticalQ box_1111111111011 :=
  cornerCheck_split box_1111111111011 true check_11111111110110 check_11111111110111

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_split box_111111111101 false check_1111111111010 check_1111111111011

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 true check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def box_11111111111000 : RayRectangle := box_1111111111100.half false false

private def pw857 := cornerPower qLo qHi (123447/128000:ℚ) (9442118447439,9442118447446) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (122553/128000:ℚ) (9333969171681,9333969171688) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (124553/128000:ℚ) (9576549057639,9576549057645) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (130553/128000:ℚ) (10317964831137,10317964831142) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw744,pw546,![pw857,pw858,pw859,pw860]⟩

private def pw861 := cornerPower qLo qHi (124391/128000:ℚ) (9556814673506,9556814673512) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (123609/128000:ℚ) (9461765144135,9461765144142) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (125609/128000:ℚ) (9705555710389,9705555710394) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (129609/128000:ℚ) (10199965973718,10199965973723) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw744,pw730,![pw861,pw862,pw863,pw864]⟩

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_leaf box_11111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt202 pt206 pt221 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def pw865 := cornerPower qLo qHi (7823/8000:ℚ) (9651603304101,9651603304106) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (3901/4000:ℚ) (9610571257516,9610571257521) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (8177/8000:ℚ) (10352935317565,10352935317570) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw0,pw730,![pw865,pw866,pw866,pw867]⟩

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_leaf box_11111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt221 pt222 pt203 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def box_11111111111010 : RayRectangle := box_1111111111101.half false false

private def box_111111111110100 : RayRectangle := box_11111111111010.half true false

private def pw868 := cornerPower qLo qHi (124863/128000:ℚ) (9614354250203,9614354250208) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (124137/128000:ℚ) (9525903365117,9525903365123) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (126137/128000:ℚ) (9770297674229,9770297674234) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (129137/128000:ℚ) (10141154577397,10141154577401) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw744,pw798,![pw868,pw869,pw870,pw871]⟩

private theorem check_111111111110100 : CornerCheck form profiles criticalQ box_111111111110100 :=
  cornerCheck_leaf box_111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt206 pt210 pt222 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111111110101 : RayRectangle := box_11111111111010.half true true

private def box_1111111111101010 : RayRectangle := box_111111111110101.half false false

private def pw872 := cornerPower qLo qHi (248949/256000:ℚ) (9566984532291,9566984532297) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (247051/256000:ℚ) (9451636723829,9451636723835) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (253051/256000:ℚ) (9818035891753,9818035891757) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (257051/256000:ℚ) (10065148230294,10065148230297) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw830,pw798,![pw872,pw873,pw874,pw875]⟩

private def pw876 := cornerPower qLo qHi (249893/256000:ℚ) (9624546657032,9624546657037) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (248107/256000:ℚ) (9515749650911,9515749650917) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (254107/256000:ℚ) (9883053189431,9883053189434) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (256107/256000:ℚ) (10006625457754,10006625457757) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw830,pw645,![pw876,pw877,pw878,pw879]⟩

private theorem check_1111111111101010 : CornerCheck form profiles criticalQ box_1111111111101010 :=
  cornerCheck_leaf box_1111111111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt210 pt211 pt225 pt226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111111111101011 : RayRectangle := box_111111111110101.half false true

private def pw880 := cornerPower qLo qHi (25067/25600:ℚ) (9672021201815,9672021201820) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (24933/25600:ℚ) (9590201364815,9590201364821) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (25333/25600:ℚ) (9835198360402,9835198360406) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (25733/25600:ℚ) (10082468789079,10082468789083) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw744,pw645,![pw880,pw881,pw882,pw883]⟩

private theorem check_1111111111101011 : CornerCheck form profiles criticalQ box_1111111111101011 :=
  cornerCheck_leaf box_1111111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt225 pt226 pt224 pt227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111111111110101 : CornerCheck form profiles criticalQ box_111111111110101 :=
  cornerCheck_split box_111111111110101 false check_1111111111101010 check_1111111111101011

private theorem check_11111111111010 : CornerCheck form profiles criticalQ box_11111111111010 :=
  cornerCheck_split box_11111111111010 true check_111111111110100 check_111111111110101

private def box_11111111111011 : RayRectangle := box_1111111111101.half false true

private def pw884 := cornerPower qLo qHi (3941/4000:ℚ) (9767228658451,9767228658456) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (1967/2000:ℚ) (9739746159539,9739746159544) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (4059/4000:ℚ) (10234788479879,10234788479883) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw0,pw645,![pw884,pw885,pw885,pw886]⟩

private theorem check_11111111111011 : CornerCheck form profiles criticalQ box_11111111111011 :=
  cornerCheck_leaf box_11111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt222 pt227 pt223 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_split box_1111111111101 false check_11111111111010 check_11111111111011

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 true check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 false check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 false check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(23721/100000:ℚ), (38223/100000:ℚ), (4757/12500:ℚ)], ![(23721/100000:ℚ), (33223/100000:ℚ), (2691/6250:ℚ)], ![(18721/100000:ℚ), (40723/100000:ℚ), (10139/25000:ℚ)], ![(18721/100000:ℚ), (38223/100000:ℚ), (2691/6250:ℚ)], ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)], ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfDirectBox10Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(23721/100000:ℚ), (38223/100000:ℚ), (4757/12500:ℚ)], ![(23721/100000:ℚ), (33223/100000:ℚ), (2691/6250:ℚ)], ![(18721/100000:ℚ), (40723/100000:ℚ), (10139/25000:ℚ)], ![(18721/100000:ℚ), (38223/100000:ℚ), (2691/6250:ℚ)], ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)], ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfDirectBox10Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfDirectBox10Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

