-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:07:36.333442+00:00
-- url     : https://prove2.me/submissions/39dca816-8895-4092-b9c8-defeecdf5da6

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox011Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(467509/500000:ℚ), (414027/500000:ℚ), (-11923/15625:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)] ![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)] ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)] ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)] ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)] ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)] ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)] ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)] ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]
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

private def diagRadius : ℚ := (1/256:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (11923/15625:ℚ) (6514344918216,6514344918238) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (43173/15625:ℚ) (50071440770896,50071440771442) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1612117/2000000:ℚ) (7105497844076,7105497844095) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (612117/2000000:ℚ) (1531155603175,1531155603197) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4612117/2000000:ℚ) (37595498714892,37595498715230) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (795563/1000000:ℚ) (6959418107962,6959418107982) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (204437/1000000:ℚ) (807723391068,807723391085) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1795563/1000000:ℚ) (25287069028849,25287069029009) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1677099/2000000:ℚ) (7564772364372,7564772364390) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (677099/2000000:ℚ) (1796671955707,1796671955730) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (322901/2000000:ℚ) (555612666529,555612666543) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (2677099/2000000:ℚ) (15874893946402,15874893946455) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (64/177:ℚ) (6556004103482,6556004103556) (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_sharp box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (169809/200000:ℚ) (7715389194285,7715389194302) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (30191/200000:ℚ) (499463877117,499463877130) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (369809/200000:ℚ) (26491207019091,26491207019267) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw21,pw23]⟩

private def pw24 := cornerPower qLo qHi (25697/31250:ℚ) (7333808149139,7333808149158) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (5036/15625:ℚ) (1661956172944,1661956172968) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (56947/31250:ℚ) (25886553923051,25886553923220) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1730581/2000000:ℚ) (7950675424935,7950675424950) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (269419/2000000:ℚ) (416993064957,416993064969) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (730581/2000000:ℚ) (2026740889831,2026740889856) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (2730581/2000000:ℚ) (16380481456758,16380481456815) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/37:ℚ) (7061426198534,7061426198600) (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_sharp box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def pw35 := cornerPower qLo qHi (13774/15625:ℚ) (8188560024599,8188560024613) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1851/15625:ℚ) (340148979485,340148979495) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw35,pw36,pw36,pw35]⟩

private def pw37 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (64/117:ℚ) (7784984129384,7784984129437) (by decide +kernel)

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_sharp box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw38,pw39,pw40] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw41 := cornerPower qLo qHi (414027/500000:ℚ) (7415254274797,7415254274815) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (585973/500000:ℚ) (12859259595555,12859259595579) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw41,pw41,pw42,pw41]⟩

private def pw43 := cornerPower qLo qHi (1742081/2000000:ℚ) (8034577252742,8034577252756) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (742081/2000000:ℚ) (2077537793999,2077537794024) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (2257919/2000000:ℚ) (12119737931533,12119737931552) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw43,pw44,pw45,pw44]⟩

private def gap3Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw46 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw48 := cornerPower (2-qHi) (2-qLo) (64/115:ℚ) (7840893250577,7840893250629) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw46,pw47,pw48] (by decide +kernel) (gx:=gap3Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def pw49 := cornerPower qLo qHi (170959/200000:ℚ) (7798369026486,7798369026502) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (70959/200000:ℚ) (1935223809042,1935223809067) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (129041/200000:ℚ) (4993189277059,4993189277085) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower qLo qHi (1795563/2000000:ℚ) (8429023009665,8429023009678) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (204437/2000000:ℚ) (269241130355,269241130365) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1204437/2000000:ℚ) (4476292899034,4476292899061) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (795563/2000000:ℚ) (2319806035986,2319806036011) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw52,pw53,pw54,pw55]⟩

private def gap4Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_sharp box_0110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap4Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0111 : RayRectangle := box_011.half false true

private def pw60 := cornerPower qLo qHi (914027/1000000:ℚ) (8672044911018,8672044911029) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (85973/1000000:ℚ) (204646282526,204646282534) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1085973/1000000:ℚ) (11396508422027,11396508422040) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw60,pw61,pw62,pw61]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw63 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw39,pw64,pw33] (by decide +kernel) (gx:=gap5Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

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

private def pw65 := cornerPower qLo qHi (3482153/4000000:ℚ) (8027235658726,8027235658741) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1517847/4000000:ℚ) (2152767207080,2152767207105) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (6482153/4000000:ℚ) (21493250811917,21493250812031) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw65,pw66,pw65,pw67]⟩

private def pw68 := cornerPower qLo qHi (709427/800000:ℚ) (8265955308596,8265955308609) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (290573/800000:ℚ) (2008530573426,2008530573450) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (309427/800000:ℚ) (2218975963639,2218975963664) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (909427/800000:ℚ) (12253137731327,12253137731346) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap6Cap : ℚ := 4*(pw72.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (64/119:ℚ) (7730411260646,7730411260700) (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_sharp box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt13 pt6 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw73,pw31,pw74] (by decide +kernel) (gx:=gap1Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw75 := cornerPower qLo qHi (1784063/2000000:ℚ) (8343618973512,8343618973525) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1215937/2000000:ℚ) (4544222767914,4544222767941) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (2784063/2000000:ℚ) (16891895188543,16891895188606) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw75,pw76,pw75,pw77]⟩

private def pw78 := cornerPower qLo qHi (908277/1000000:ℚ) (8585737356005,8585737356017) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (591723/1000000:ℚ) (4353276870034,4353276870062) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (408277/1000000:ℚ) (2417564830144,2417564830170) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw78,pw79,pw80,pw78]⟩

private def pw81 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw81.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_sharp box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw82,pw56,pw83] (by decide +kernel) (gx:=gap1Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw84 := cornerPower qLo qHi (3493653/4000000:ℚ) (8069294189944,8069294189959) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (506347/4000000:ℚ) (377849660092,377849660103) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (493653/4000000:ℚ) (362946413575,362946413586) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (4493653/4000000:ℚ) (12025503763947,12025503763965) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1789813/2000000:ℚ) (8386280867330,8386280867343) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (710187/2000000:ℚ) (1937805022243,1937805022267) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (289813/2000000:ℚ) (468118416788,468118416800) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw88,pw89,pw90,pw88]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw81.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt14 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw39,pw73,pw91] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def pw92 := cornerPower qLo qHi (7073279/8000000:ℚ) (8227224077741,8227224077755) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1926721/8000000:ℚ) (1047281428824,1047281428843) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1073279/8000000:ℚ) (414299687555,414299687567) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8073279/8000000:ℚ) (10145569044655,10145569044659) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw72,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (7138261/8000000:ℚ) (8347342195839,8347342195852) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1861739/8000000:ℚ) (991853217664,991853217683) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (861739/8000000:ℚ) (292556142118,292556142127) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (6138261/8000000:ℚ) (6571410020704,6571410020726) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw72,![pw96,pw97,pw98,pw99]⟩

private def gap9Cap : ℚ := 4*(pw72.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw72 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_sharp box_1001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt7 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw81,pw101,pw102] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001011 : RayRectangle := box_100101.half true true

private def pw103 := cornerPower qLo qHi (3612117/4000000:ℚ) (8507246999642,8507246999655) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1387883/4000000:ℚ) (1868019603301,1868019603325) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (387883/4000000:ℚ) (247664406803,247664406812) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2612117/4000000:ℚ) (5089500545713,5089500545739) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw107.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw109 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_sharp box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw108,pw109] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw110 := cornerPower qLo qHi (3665599/4000000:ℚ) (8707752700571,8707752700582) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (2334401/4000000:ℚ) (4258942623370,4258942623397) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (665599/4000000:ℚ) (582849176663,582849176677) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (2665599/4000000:ℚ) (5255648457253,5255648457279) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw110,pw111,pw112,pw113]⟩

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw114,pw115,pw64] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw116 := cornerPower qLo qHi (7191743/8000000:ℚ) (8446684012370,8446684012383) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (2808257/8000000:ℚ) (1902794236087,1902794236111) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (191743/8000000:ℚ) (27025489533,27025489537) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (6191743/8000000:ℚ) (6662389584286,6662389584308) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw72,pw15,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (7363689/8000000:ℚ) (8768998378947,8768998378958) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4636311/8000000:ℚ) (4212062076195,4212062076223) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (363689/8000000:ℚ) (74543541324,74543541329) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4363689/8000000:ℚ) (3826313061739,3826313061767) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw72,pw3,![pw120,pw121,pw122,pw123]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw107.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_sharp box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw114,pw124,pw56] (by decide +kernel) (gx:=gap12Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw125 := cornerPower qLo qHi (369809/400000:ℚ) (8830402339751,8830402339761) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (230191/400000:ℚ) (4165373318094,4165373318122) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (30191/400000:ℚ) (166487959038,166487959045) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (169809/400000:ℚ) (2571796398093,2571796398120) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw125,pw126,pw127,pw128]⟩

private def gap13Cap : ℚ := 4*(pw100.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_sharp box_1001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw114,pw130,pw131] (by decide +kernel) (gx:=gap13Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def pw132 := cornerPower qLo qHi (467509/500000:ℚ) (8989814887730,8989814887739) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (532491/500000:ℚ) (11049343338629,11049343338639) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw132,pw133,pw132,pw132]⟩

private def pw134 := cornerPower qLo qHi (1902527/2000000:ℚ) (9238631276190,9238631276198) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2097473/2000000:ℚ) (10783393231411,10783393231420) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (902527/2000000:ℚ) (2833249608615,2833249608642) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw134,pw135,pw136,pw136]⟩

private def pw137 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw139 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt26 pt16 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw138,pw129,pw139] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw140 := cornerPower qLo qHi (767509/800000:ℚ) (9363977394818,9363977394825) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (832491/800000:ℚ) (10651316858316,10651316858323) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (167509/800000:ℚ) (838934966362,838934966379) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw140,pw141,pw142,pw142]⟩

private def pw143 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw144 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw145 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt27 pt22 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw144,pw145,pw63] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw146 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (937893/1000000:ℚ) (9033665720757,9033665720766) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (812107/1000000:ℚ) (7190190499969,7190190499988) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (187893/1000000:ℚ) (706603086057,706603086072) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (437893/1000000:ℚ) (2701355446959,2701355446986) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (1507127/1600000:ℚ) (9095745787837,9095745787846) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (1292873/1600000:ℚ) (7133281222291,7133281222310) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (107127/1600000:ℚ) (137690407308,137690407315) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (507127/1600000:ℚ) (1618447299543,1618447299566) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw72,pw146,![pw151,pw152,pw153,pw154]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw156 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_sharp box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt29 pt24 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw19,pw155,pw156] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def pw157 := cornerPower qLo qHi (3784063/4000000:ℚ) (9157982628244,9157982628253) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (3215937/4000000:ℚ) (7076539019555,7076539019574) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (215937/4000000:ℚ) (97879298561,97879298567) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (784063/4000000:ℚ) (755627445650,755627445666) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw7,pw146,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def pw162 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_sharp box_1011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt30 pt25 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw19,pw161,pw162] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def pw163 := cornerPower qLo qHi (967509/1000000:ℚ) (9489945853986,9489945853992) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1032491/1000000:ℚ) (10519842183363,10519842183369) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (32491/1000000:ℚ) (43772392688,43772392692) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw163,pw164,pw165,pw165]⟩

private def pw166 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw166.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw167 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_sharp box_101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw167,pw168,pw145] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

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

private def pw169 := cornerPower qLo qHi (711727/800000:ℚ) (8308470447568,8308470447582) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (88273/800000:ℚ) (303931327815,303931327825) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (288273/800000:ℚ) (1983390745098,1983390745123) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (511727/800000:ℚ) (4925330792836,4925330792863) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (7203243/8000000:ℚ) (8468101668661,8468101668674) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (1796757/8000000:ℚ) (937545395621,937545395639) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2796757/8000000:ℚ) (1890458898655,1890458898679) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (4203243/8000000:ℚ) (3605738954495,3605738954523) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw72,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_sharp box_1100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt20 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw177,pw39,pw37] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw178 := cornerPower qLo qHi (56947/62500:ℚ) (8628851307735,8628851307747) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (10589/31250:ℚ) (1799183390506,1799183390529) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (25697/62500:ℚ) (2444602716378,2444602716404) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw178,pw179,pw179,pw180]⟩

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_sharp box_1100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw57,pw57,pw131] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw181 := cornerPower qLo qHi (3677099/4000000:ℚ) (8751091424138,8751091424149) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1322901/4000000:ℚ) (1731305763501,1731305763524) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2322901/4000000:ℚ) (4225736626248,4225736626276) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (677099/4000000:ℚ) (598890651901,598890651915) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_sharp box_110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt11 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw38,pw82,pw185] (by decide +kernel) (gx:=gap7Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw186 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (7310207/8000000:ℚ) (8668268871480,8668268871491) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (3689793/8000000:ℚ) (2933007326442,2933007326469) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (689793/8000000:ℚ) (205594529450,205594529458) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (4310207/8000000:ℚ) (3752251806113,3752251806141) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw186,![pw187,pw188,pw189,pw190]⟩

private def pw191 := cornerPower qLo qHi (14480959/16000000:ℚ) (8537588340679,8537588340691) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (5519041/16000000:ℚ) (1850721200992,1850721201016) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (2519041/16000000:ℚ) (533897373530,533897373543) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (9480959/16000000:ℚ) (4363040008479,4363040008507) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw100,pw15,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (2930581/3200000:ℚ) (8698820676815,8698820676827) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1469419/3200000:ℚ) (2912566273755,2912566273782) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (469419/3200000:ℚ) (477300836718,477300836731) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (1530581/3200000:ℚ) (3107037958054,3107037958082) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw100,pw186,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap16Cap : ℚ := 4*(pw199.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw199 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw81.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw81 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw200 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_sharp box_110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw200,pw124,pw58] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw201 := cornerPower qLo qHi (290269/320000:ℚ) (8567969530386,8567969530398) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (109731/320000:ℚ) (1833482267277,1833482267301) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (69731/320000:ℚ) (893700785320,893700785337) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (170269/320000:ℚ) (3678726176042,3678726176070) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw72,pw15,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (3671349/4000000:ℚ) (8729412136077,8729412136088) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1828651/4000000:ℚ) (2892178031302,2892178031329) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (828651/4000000:ℚ) (824858835553,824858835570) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1671349/4000000:ℚ) (2507901942787,2507901942813) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw72,pw186,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw209.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_sharp box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw200,pw168,pw114] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def pw210 := cornerPower qLo qHi (29273319/32000000:ℚ) (8683539815125,8683539815136) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (14726681/32000000:ℚ) (2922780204873,2922780204900) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3726681/32000000:ℚ) (331068620839,331068620849) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (16273319/32000000:ℚ) (3424033266065,3424033266093) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw199,pw186,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (29617211/32000000:ℚ) (8845778027679,8845778027689) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (18382789/32000000:ℚ) (4153731161186,4153731161213) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (3382789/32000000:ℚ) (283971405423,283971405433) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (12617211/32000000:ℚ) (2287596250460,2287596250486) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw199,pw3,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap19Cap : ℚ := 4*(pw218.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw218 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw219 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_1100100100 : CornerCheck form profiles criticalQ box_1100100100 :=
  cornerCheck_sharp box_1100100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt25 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw219,pw107,pw162] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1100100101 : RayRectangle := box_110010010.half false true

private def pw220 := cornerPower qLo qHi (14824851/16000000:ℚ) (8861163585693,8861163585703) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (9175149/16000000:ℚ) (4142101034920,4142101034948) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (2175149/16000000:ℚ) (423079915995,423079916007) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (5824851/16000000:ℚ) (2015870939093,2015870939118) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw100,pw3,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw224.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw224 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw225 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_1100100101 : CornerCheck form profiles criticalQ box_1100100101 :=
  cornerCheck_sharp box_1100100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt39 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw219,pw108,pw225] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private def pw226 := cornerPower qLo qHi (7428671/8000000:ℚ) (8891964294022,8891964294032) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (4571329/8000000:ℚ) (4118876909684,4118876909711) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1571329/8000000:ℚ) (758075167138,758075167155) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2428671/8000000:ℚ) (1511580058306,1511580058328) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw72,pw3,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_sharp box_110010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw219,pw168,pw230] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw231 := cornerPower qLo qHi (7375189/8000000:ℚ) (8790713870746,8790713870757) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3624811/8000000:ℚ) (2851560366647,2851560366674) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2624811/8000000:ℚ) (1709585829096,1709585829120) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (2375189/8000000:ℚ) (1459162809720,1459162809742) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw186,![pw231,pw232,pw233,pw234]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_sharp box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt35 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw200,pw38,pw162] (by decide +kernel) (gx:=gap11Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw235 := cornerPower qLo qHi (3730581/4000000:ℚ) (8953683954594,8953683954603) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2269419/4000000:ℚ) (4072573417209,4072573417237) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (1269419/4000000:ℚ) (1621688815410,1621688815433) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (730581/4000000:ℚ) (675580296609,675580296625) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw235,pw236,pw237,pw238]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_sharp box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw219,pw32,pw115] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw239 := cornerPower qLo qHi (29399/31250:ℚ) (9077595254801,9077595254810) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (8738/15625:ℚ) (3980547473766,3980547473794) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1851/31250:ℚ) (113382993160,113382993167) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw239,pw240,pw240,pw241]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_sharp box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt47 pt36 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw219,pw114,pw115] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw242 := cornerPower qLo qHi (3742081/4000000:ℚ) (8997469759767,8997469759776) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (1257919/4000000:ℚ) (1598465423759,1598465423781) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (4257919/4000000:ℚ) (11041085370061,11041085370071) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw242,pw243,pw244,pw243]⟩

private def pw245 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw246 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt36 pt12 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw38,pw245,pw246] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw247 := cornerPower qLo qHi (1914027/2000000:ℚ) (9327297889802,9327297889809) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (1085973/2000000:ℚ) (3798836140677,3798836140705) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (2085973/2000000:ℚ) (10689835783561,10689835783569) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw247,pw248,pw249,pw248]⟩

private def pw250 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_sharp box_11011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw250,pw138,pw162] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def box_111000000 : RayRectangle := box_11100000.half true false

private def box_1110000000 : RayRectangle := box_111000000.half false false

private def pw251 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (7482153/8000000:ℚ) (8993642023169,8993642023178) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (5517847/8000000:ℚ) (5550259920687,5550259920712) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (517847/8000000:ℚ) (130513751878,130513751885) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (2482153/8000000:ℚ) (1564676927259,1564676927281) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw251,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (29961103/32000000:ℚ) (9009121951533,9009121951542) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (22038897/32000000:ℚ) (5537315617436,5537315617461) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (3038897/32000000:ℚ) (239596491286,239596491295) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (8961103/32000000:ℚ) (1329997860046,1329997860067) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw199,pw251,![pw256,pw257,pw258,pw259]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw260 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw261 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_1110000000 : CornerCheck form profiles criticalQ box_1110000000 :=
  cornerCheck_sharp box_1110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt51 pt43 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw260,pw130,pw261] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110000001 : RayRectangle := box_111000000.half false true

private def pw262 := cornerPower qLo qHi (14996797/16000000:ℚ) (9024611702804,9024611702813) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (11003203/16000000:ℚ) (5524382472351,5524382472376) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (2003203/16000000:ℚ) (371310928202,371310928214) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (3996797/16000000:ℚ) (1109701265057,1109701265076) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw100,pw251,![pw262,pw263,pw264,pw265]⟩

private theorem check_1110000001 : CornerCheck form profiles criticalQ box_1110000001 :=
  cornerCheck_sharp box_1110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt52 pt44 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw260,pw101,pw246] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_split box_111000000 false check_1110000000 check_1110000001

private def box_111000001 : RayRectangle := box_11100000.half true true

private def pw266 := cornerPower qLo qHi (15168743/16000000:ℚ) (9189159750975,9189159750983) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (12831257/16000000:ℚ) (7048230680496,7048230680515) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (1831257/16000000:ℚ) (322079264075,322079264085) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (2168743/16000000:ℚ) (421106744123,421106744135) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw100,pw146,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw270.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw271 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_sharp box_111000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt31 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw19,pw101,pw271] (by decide +kernel) (gx:=gap16Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 true check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half false true

private def box_111000010 : RayRectangle := box_11100001.half true false

private def pw272 := cornerPower qLo qHi (1878661/2000000:ℚ) (9055620656406,9055620656415) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (1371339/2000000:ℚ) (5498549684028,5498549684053) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (371339/2000000:ℚ) (693395824018,693395824033) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (378661/2000000:ℚ) (715190481671,715190481686) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw72,pw251,![pw272,pw273,pw274,pw275]⟩

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_sharp box_111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt53 pt45 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw260,pw155,pw39] (by decide +kernel) (gx:=gap18Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half true true

private def pw276 := cornerPower qLo qHi (7600617/8000000:ℚ) (9220375962285,9220375962293) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (6399383/8000000:ℚ) (7019964241532,7019964241552) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1399383/8000000:ℚ) (630870564524,630870564539) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (600617/8000000:ℚ) (165090379784,165090379792) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw72,pw146,![pw276,pw277,pw278,pw279]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_sharp box_111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw19,pw280,pw81] (by decide +kernel) (gx:=gap18Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 true check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw281 := cornerPower qLo qHi (1908277/2000000:ℚ) (9282925511959,9282925511966) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (1591723/2000000:ℚ) (6963557240507,6963557240527) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (591723/2000000:ℚ) (1451092290010,1451092290032) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (91723/2000000:ℚ) (75586751176,75586751182) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw146,![pw281,pw282,pw283,pw284]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt56 pt47 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw19,pw32,pw271] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw285 := cornerPower qLo qHi (7772563/8000000:ℚ) (9553162780918,9553162780924) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8227437/8000000:ℚ) (10454331094389,10454331094395) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (1227437/8000000:ℚ) (512503277615,512503277628) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw285,pw286,pw287,pw287]⟩

private def pw288 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_sharp box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt56 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw167,pw280,pw155] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw289 := cornerPower qLo qHi (3902527/4000000:ℚ) (9616534479788,9616534479794) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (4097473/4000000:ℚ) (10388971166718,10388971166724) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1097473/4000000:ℚ) (1287597780576,1287597780597) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw289,pw290,pw291,pw291]⟩

private def pw292 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw293 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw294 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_sharp box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt57 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw292,pw293,pw294] (by decide +kernel) (gx:=gap11Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw295 := cornerPower qLo qHi (769809/800000:ℚ) (9408492154576,9408492154582) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (630191/800000:ℚ) (6851247991306,6851247991326) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (430191/800000:ℚ) (3740810139738,3740810139766) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (230191/800000:ℚ) (1388457772697,1388457772718) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw146,![pw295,pw296,pw297,pw298]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_sharp box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt57 pt48 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw18,pw250,pw293] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw299 := cornerPower qLo qHi (1967509/2000000:ℚ) (9743741123994,9743741123999) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (2032491/2000000:ℚ) (10258705790491,10258705790496) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1032491/2000000:ℚ) (3506614061120,3506614061148) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw299,pw300,pw301,pw301]⟩

private def pw302 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw292,pw162,pw302] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def pw303 := cornerPower qLo qHi (3795563/4000000:ℚ) (9202133978127,9202133978135) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (2204437/4000000:ℚ) (3889300134008,3889300134036) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3204437/4000000:ℚ) (7036473063018,7036473063037) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (1204437/4000000:ℚ) (1492097633010,1492097633032) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw146,pw3,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower qLo qHi (60649/62500:ℚ) (9534680365323,9534680365329) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (24363/31250:ℚ) (6739614141582,6739614141603) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (33101/62500:ℚ) (3651646173147,3651646173175) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw146,pw146,![pw307,pw308,pw308,pw309]⟩

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_sharp box_111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt60 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw18,pw19,pw302] (by decide +kernel) (gx:=gap14Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_111101 : RayRectangle := box_11110.half false true

private def pw310 := cornerPower qLo qHi (3914027/4000000:ℚ) (9661487979442,9661487979447) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (3085973/4000000:ℚ) (6628658603147,6628658603168) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (4085973/4000000:ℚ) (10342795148208,10342795148213) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw146,![pw310,pw311,pw312,pw311]⟩

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_sharp box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt63 pt50 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw131,pw167,pw131] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw313 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (7784063/8000000:ℚ) (9575575142400,9575575142406) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (7215937/8000000:ℚ) (8491766271426,8491766271438) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (4215937/8000000:ℚ) (3623013656139,3623013656167) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (3215937/8000000:ℚ) (2358846339850,2358846339876) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw313,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (1569809/1600000:ℚ) (9702582382750,9702582382755) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (1430191/1600000:ℚ) (8370881794342,8370881794355) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (1230191/1600000:ℚ) (6592962301223,6592962301244) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (1030191/1600000:ℚ) (4976816560882,4976816560908) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw146,pw313,![pw318,pw319,pw320,pw321]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw166.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw166 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt65 pt63 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw56,pw131,pw58] (by decide +kernel) (gx:=gap14Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw322 := cornerPower qLo qHi (3967509/4000000:ℚ) (9871563663533,9871563663537) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (4032491/4000000:ℚ) (10129048059159,10129048059163) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (3032491/4000000:ℚ) (6447504643704,6447504643726) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw146,pw0,![pw322,pw323,pw324,pw324]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw325 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw326 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt61 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw292,pw131,pw326] (by decide +kernel) (gx:=gap14Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw327 := cornerPower qLo qHi (7914027/8000000:ℚ) (9830206201523,9830206201527) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (7085973/8000000:ℚ) (8250638199208,8250638199222) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8085973/8000000:ℚ) (10170864562227,10170864562231) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw0,pw313,![pw327,pw328,pw329,pw328]⟩

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_sharp box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt66 pt64 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw56,pw292,pw37] (by decide +kernel) (gx:=gap15Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def pw330 := cornerPower qLo qHi (123149/125000:ℚ) (9766317352054,9766317352059) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (55613/62500:ℚ) (8310679735218,8310679735231) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (95601/125000:ℚ) (6537850052483,6537850052505) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw313,pw313,![pw330,pw331,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (7967509/8000000:ℚ) (9935705237351,9935705237354) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (8032491/8000000:ℚ) (10064447692950,10064447692953) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (7032491/8000000:ℚ) (8152156870759,8152156870773) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw313,pw0,![pw333,pw334,pw335,pw335]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw109,pw37,pw37] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw336 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (3169809/3200000:ℚ) (9850876922169,9850876922173) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (3030191/3200000:ℚ) (9172086221276,9172086221284) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (2830191/3200000:ℚ) (8231277459196,8231277459210) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (2630191/3200000:ℚ) (7328588358491,7328588358509) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw313,pw336,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (15914027/16000000:ℚ) (9914968956226,9914968956230) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (15085973/16000000:ℚ) (9109813947781,9109813947790) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16085973/16000000:ℚ) (10085298733574,10085298733578) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw336,![pw341,pw342,pw343,pw342]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw31.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt68 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw137,pw109,pw137] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw344 := cornerPower qLo qHi (248149/250000:ℚ) (9882903763868,9882903763872) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (118113/125000:ℚ) (9140930513288,9140930513297) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (220601/250000:ℚ) (8201342978964,8201342978977) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw336,pw336,![pw344,pw345,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (15967509/16000000:ℚ) (9967833486264,9967833486267) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (16032491/16000000:ℚ) (10032204746286,10032204746289) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (15032491/16000000:ℚ) (9058679679911,9058679679920) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw336,pw0,![pw347,pw348,pw349,pw349]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw129.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt70 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw109,pw137,pw137] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw350 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (6369809/6400000:ℚ) (9925335098143,9925335098147) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (6230191/6400000:ℚ) (9582742902444,9582742902450) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (6030191/6400000:ℚ) (9099770798531,9099770798540) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (5830191/6400000:ℚ) (8626079778836,8626079778847) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw336,pw350,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (31914027/32000000:ℚ) (9957450979540,9957450979543) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (31085973/32000000:ℚ) (9551078929592,9551078929598) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (32085973/32000000:ℚ) (10042615942837,10042615942840) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw350,![pw355,pw356,pw357,pw356]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw129.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt72 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw288,pw109,pw288] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw358 := cornerPower qLo qHi (498149/500000:ℚ) (9941388252411,9941388252414) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (243113/250000:ℚ) (9566906081219,9566906081225) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (470601/500000:ℚ) (9084233535163,9084233535172) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw350,pw350,![pw358,pw359,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (31967509/32000000:ℚ) (9983911962047,9983911962050) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (32032491/32000000:ℚ) (10016097596086,10016097596089) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (31032491/32000000:ℚ) (9525047623707,9525047623713) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw350,pw0,![pw361,pw362,pw363,pw363]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw143.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt74 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw109,pw288,pw288] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw364 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (12769809/12800000:ℚ) (9962641733731,9962641733734) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (12630191/12800000:ℚ) (9790551043814,9790551043818) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (12430191/12800000:ℚ) (9545968384760,9545968384766) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (12230191/12800000:ℚ) (9303676999035,9303676999043) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw350,pw364,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (63914027/64000000:ℚ) (9978717119806,9978717119809) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (63085973/64000000:ℚ) (9774588263583,9774588263588) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (64085973/64000000:ℚ) (10021299610782,10021299610785) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw364,![pw369,pw370,pw371,pw370]⟩

private def pw372 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw143.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt79 pt76 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw325,pw109,pw325] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw373 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (127784063/128000000:ℚ) (9973274755099,9973274755103) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (127215937/128000000:ℚ) (9903087333380,9903087333384) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (124215937/128000000:ℚ) (9535505886700,9535505886706) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (123215937/128000000:ℚ) (9414122161530,9414122161537) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw350,pw373,![pw374,pw375,pw376,pw377]⟩

private def pw378 := cornerPower qLo qHi (127914027/128000000:ℚ) (9989356467995,9989356467998) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (127085973/128000000:ℚ) (9887057044664,9887057044667) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (128085973/128000000:ℚ) (10010647714649,10010647714652) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw373,![pw378,pw379,pw380,pw379]⟩

private def pw381 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw288.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw325,pw109,pw325] (by decide +kernel) (gx:=gap29Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def pw382 := cornerPower qLo qHi (25569809/25600000:ℚ) (9981314416195,9981314416198) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (25430191/25600000:ℚ) (9895070990950,9895070990954) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (25230191/25600000:ℚ) (9772010953589,9772010953594) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (25030191/25600000:ℚ) (9649520229377,9649520229382) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw364,pw373,![pw382,pw383,pw384,pw385]⟩

private def pw386 := cornerPower qLo qHi (63967509/64000000:ℚ) (9991954786004,9991954786007) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (64032491/64000000:ℚ) (10008047603527,10008047603530) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (63032491/64000000:ℚ) (9761457663129,9761457663133) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw364,pw0,![pw386,pw387,pw388,pw388]⟩

private def pw389 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw389.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw389 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt78 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw109,pw325,pw325] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def pw390 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (255784063/256000000:ℚ) (9986634078085,9986634078088) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (255215937/256000000:ℚ) (9951500126319,9951500126323) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (252215937/256000000:ℚ) (9766733782287,9766733782291) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (251215937/256000000:ℚ) (9705429386109,9705429386114) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw364,pw390,![pw391,pw392,pw393,pw394]⟩

private def pw395 := cornerPower qLo qHi (255914027/256000000:ℚ) (9994677711093,9994677711096) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (255085973/256000000:ℚ) (9943469338901,9943469338905) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (256085973/256000000:ℚ) (10005323334566,10005323334569) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw0,pw390,![pw395,pw396,pw397,pw396]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw288.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw398 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw389.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw389 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt82 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw325,pw109,pw325] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half false false

private def pw399 := cornerPower qLo qHi (51169809/51200000:ℚ) (9990655595824,9990655595827) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (51030191/51200000:ℚ) (9947484433506,9947484433510) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (50830191/51200000:ℚ) (9885762905275,9885762905279) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (50630191/51200000:ℚ) (9824183274316,9824183274320) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw373,pw390,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower qLo qHi (127967509/128000000:ℚ) (9995977094278,9995977094281) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (128032491/128000000:ℚ) (10004023503102,10004023503106) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (127032491/128000000:ℚ) (9880463141106,9880463141110) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw373,pw0,![pw403,pw404,pw405,pw405]⟩

private def pw406 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw406.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw406 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt84 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw109,pw325,pw325] (by decide +kernel) (gx:=gap31Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half false true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half true false

private def pw407 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (511784063/512000000:ℚ) (9993316214321,9993316214324) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (511215937/512000000:ℚ) (9975739185002,9975739185005) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (508215937/512000000:ℚ) (9883112892080,9883112892084) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (507215937/512000000:ℚ) (9852308376133,9852308376137) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw373,pw407,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (511914027/512000000:ℚ) (9997338724829,9997338724832) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (511085973/512000000:ℚ) (9971719884588,9971719884591) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (512085973/512000000:ℚ) (10002661536584,10002661536587) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw407,![pw412,pw413,pw414,pw413]⟩

private def pw415 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw406.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw406 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw325,pw109,pw325] (by decide +kernel) (gx:=gap32Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half true true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half false false

private def pw416 := cornerPower qLo qHi (102369809/102400000:ℚ) (9995327394893,9995327394896) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (102230191/102400000:ℚ) (9973729460070,9973729460074) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (102030191/102400000:ℚ) (9942820901198,9942820901201) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (101830191/102400000:ℚ) (9911947763201,9911947763205) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw390,pw407,![pw416,pw417,pw418,pw419]⟩

private def pw420 := cornerPower qLo qHi (255967509/256000000:ℚ) (9997988472461,9997988472464) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (256032491/256000000:ℚ) (10002011676881,10002011676884) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (255032491/256000000:ℚ) (9940165252779,9940165252783) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw390,pw0,![pw420,pw421,pw422,pw422]⟩

private def pw423 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw423.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw423 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt88 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw325,pw109,pw325,pw325] (by decide +kernel) (gx:=gap34Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half false true

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_split box_111111111111111111 false check_1111111111111111110 check_1111111111111111111

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 true check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 false check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 true check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 false check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 true check_11111111111110 check_11111111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)], ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)], ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)], ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)], ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)], ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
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

end HlawkaHalfThinBandBox011Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox00101Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(485809/500000:ℚ), (363941/1000000:ℚ), (-335559/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)] ![(5110809/50000000:ℚ), (43113941/100000000:ℚ), (46664441/100000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(4610809/50000000:ℚ), (43113941/100000000:ℚ), (47664441/100000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)] ![(3485809/50000000:ℚ), (46363941/100000000:ℚ), (46664441/100000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)] ![(3485809/50000000:ℚ), (45363941/100000000:ℚ), (47664441/100000000:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)] ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)] ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)] ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)]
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

private def diagRadius : ℚ := (1/1024:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (363941/1000000:ℚ) (2014886424403,2014886424427) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1636059/1000000:ℚ) (21820431588512,21820431588629) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (607677/2000000:ℚ) (1513589979362,1513589979384) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1392323/2000000:ℚ) (5632500655974,5632500655999) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (2607677/2000000:ℚ) (15227387636161,15227387636208) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (335559/1000000:ℚ) (1771582886423,1771582886447) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (2335559/1000000:ℚ) (38360624730366,38360624730716) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (664441/2000000:ℚ) (1743728371275,1743728371298) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1335559/2000000:ℚ) (5272905791764,5272905791790) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3335559/2000000:ℚ) (22494761893587,22494761893713) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/105:ℚ) (8142599372157,8142599372203) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/75:ℚ) (7022195970531,7022195970598) (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_sharp box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (3766267/8000000:ℚ) (3029937993941,3029937993968) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (6233733/8000000:ℚ) (6734142859872,6734142859893) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (9766267/8000000:ℚ) (13718888995915,13718888995947) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw20,pw18]⟩

private def pw21 := cornerPower qLo qHi (636059/2000000:ℚ) (1627157140337,1627157140360) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1363941/2000000:ℚ) (5451608900330,5451608900355) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw21,pw22]⟩

private def pw23 := cornerPower qLo qHi (775959/1600000:ℚ) (3175967654153,3175967654181) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1224041/1600000:ℚ) (6540798860174,6540798860195) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (375959/1600000:ℚ) (1007142872749,1007142872767) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (824041/1600000:ℚ) (3493490078115,3493490078143) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw32 := cornerPower qLo qHi (2550913/4000000:ℚ) (4901791567350,4901791567376) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (3449087/4000000:ℚ) (7906757213925,7906757213940) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (4550913/4000000:ℚ) (12269277448671,12269277448690) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (3823031/8000000:ℚ) (3102635733831,3102635733858) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (6176969/8000000:ℚ) (6637211023867,6637211023889) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (5823031/8000000:ℚ) (6044618141261,6044618141285) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (176969/8000000:ℚ) (23800248747,23800248751) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (515859/800000:ℚ) (4988513712278,4988513712304) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (684141/800000:ℚ) (7803882525485,7803882525501) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (115859/800000:ℚ) (467694791082,467694791095) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw39,pw40,pw39,pw41]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw28.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw45,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw47 := cornerPower qLo qHi (2607677/4000000:ℚ) (5075795878732,5075795878758) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3392323/4000000:ℚ) (7701505934074,7701505934090) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (607677/4000000:ℚ) (504529993119,504529993133) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1392323/4000000:ℚ) (1877500218656,1877500218681) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw51,pw52,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw54 := cornerPower qLo qHi (3993323/8000000:ℚ) (3324518644459,3324518644487) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (6006677/8000000:ℚ) (6349541556369,6349541556392) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (12006677/8000000:ℚ) (19031847097185,19031847097271) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw54,pw55,pw55,pw56]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/107:ℚ) (8079082658196,8079082658243) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw57,pw57,pw58] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw59 := cornerPower qLo qHi (3936559/8000000:ℚ) (3249929887183,3249929887211) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (6063441/8000000:ℚ) (6444908363864,6444908363886) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (2063441/8000000:ℚ) (1167489133416,1167489133436) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8063441/8000000:ℚ) (10125980714431,10125980714435) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (2636059/4000000:ℚ) (5163635528770,5163635528796) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3363941/4000000:ℚ) (7599629165111,7599629165128) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1363941/4000000:ℚ) (1817202966775,1817202966799) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw63,pw64,pw65,pw64]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw51,pw67,pw68] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw69 := cornerPower qLo qHi (2664441/4000000:ℚ) (5252030163240,5252030163266) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (3335559/4000000:ℚ) (7498253964566,7498253964584) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (5335559/4000000:ℚ) (15787392471259,15787392471310) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw69,pw70,pw70,pw71]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw28.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw72 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (64/97:ℚ) (8414874580544,8414874580584) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw66,pw72,pw72,pw73] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw74 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (1287477/1600000:ℚ) (7086151635481,7086151635500) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1512523/1600000:ℚ) (9147415223335,9147415223344) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1687477/1600000:ℚ) (10880302553592,10880302553601) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw75,pw76,pw77,pw75]⟩

private def pw78 := cornerPower qLo qHi (6494149/8000000:ℚ) (7185442710298,7185442710317) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (7505851/8000000:ℚ) (9038831951563,9038831951572) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (4494149/8000000:ℚ) (4009202543897,4009202543925) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (2494149/8000000:ℚ) (1576679231356,1576679231379) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw74,![pw78,pw79,pw80,pw81]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw28.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw83,pw84,pw82] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw85 := cornerPower qLo qHi (485809/500000:ℚ) (9553905001718,9553905001724) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (514191/500000:ℚ) (10453563786312,10453563786318) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw85,pw86,pw85,pw85]⟩

private def pw87 := cornerPower qLo qHi (1957427/2000000:ℚ) (9664723703954,9664723703960) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (2042573/2000000:ℚ) (10339477416826,10339477416831) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (957427/2000000:ℚ) (3111228739063,3111228739090) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw87,pw88,pw89,pw89]⟩

private def pw90 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw90.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw91 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw93,pw91] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw94 := cornerPower qLo qHi (1296743/2000000:ℚ) (5032084952357,5032084952383) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (1703257/2000000:ℚ) (7752631860289,7752631860305) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (796743/2000000:ℚ) (2325261936223,2325261936249) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (203257/2000000:ℚ) (266782186983,266782186993) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (6522531/8000000:ℚ) (7235279231727,7235279231746) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (7477469/8000000:ℚ) (8984719958702,8984719958711) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (2522531/8000000:ℚ) (1605210673905,1605210673928) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (522531/8000000:ℚ) (132389768502,132389768508) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw74,![pw98,pw99,pw100,pw101]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw83,pw43,pw103] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw104 := cornerPower qLo qHi (5201163/8000000:ℚ) (5053922974565,5053922974591) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (6798837/8000000:ℚ) (7727053291319,7727053291335) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2201163/8000000:ℚ) (1293382945313,1293382945334) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (1798837/8000000:ℚ) (939266203100,939266203118) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower qLo qHi (3268361/4000000:ℚ) (7260245137545,7260245137563) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3731639/4000000:ℚ) (8957708955356,8957708955365) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (768361/4000000:ℚ) (731783820304,731783820319) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (231639/4000000:ℚ) (109397607620,109397607626) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw74,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw113 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw113.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw114,pw115,pw116] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw117 := cornerPower qLo qHi (6550913/8000000:ℚ) (7285242768563,7285242768581) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7449087/8000000:ℚ) (8930727978931,8930727978941) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (550913/8000000:ℚ) (143966860061,143966860068) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1449087/8000000:ℚ) (666752901920,666752901935) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw74,![pw117,pw118,pw119,pw120]⟩

private def gap13Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw122 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_sharp box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw114,pw121,pw122] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw123 := cornerPower qLo qHi (785809/800000:ℚ) (9720309756949,9720309756953) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (814191/800000:ℚ) (10282607668264,10282607668269) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (185809/800000:ℚ) (988773773305,988773773323) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw123,pw124,pw125,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw126,pw127] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw128 := cornerPower qLo qHi (7872281/8000000:ℚ) (9748146881465,9748146881470) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (8127719/8000000:ℚ) (10254216226041,10254216226046) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (872281/8000000:ℚ) (298248917078,298248917088) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw128,pw129,pw130,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw92,pw131,pw116] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw132 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (14409003/16000000:ℚ) (8470446720246,8470446720259) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (15590997/16000000:ℚ) (9597881014446,9597881014452) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2409003/16000000:ℚ) (497408093700,497408093713) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (409003/16000000:ℚ) (29930642065,29930642069) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw132,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (2617527/3200000:ℚ) (7272739989189,7272739989208) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (2982473/3200000:ℚ) (8944214712297,8944214712306) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (417527/3200000:ℚ) (396419935688,396419935700) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (382473/3200000:ℚ) (344980160002,344980160013) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw112,pw74,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (7211597/8000000:ℚ) (8483672748344,8483672748356) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (7788403/8000000:ℚ) (9584038409704,9584038409710) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (711597/8000000:ℚ) (215989599369,215989599378) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (288403/8000000:ℚ) (51612646271,51612646276) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw112,pw132,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw146.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw90.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw147 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw148 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw91,pw148,pw113] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def pw149 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (27510829/32000000:ℚ) (7869607545532,7869607545547) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (30489171/32000000:ℚ) (9262087371410,9262087371418) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3510829/32000000:ℚ) (301194898726,301194898736) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (2489171/32000000:ℚ) (174632722970,174632722977) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw112,pw149,![pw150,pw151,pw152,pw153]⟩

private def pw154 := cornerPower qLo qHi (27539211/32000000:ℚ) (7882479437659,7882479437674) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (30460789/32000000:ℚ) (9248425601424,9248425601431) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1539211/32000000:ℚ) (81518144148,81518144153) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4460789/32000000:ℚ) (440237352998,440237353010) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw149,![pw154,pw155,pw156,pw157]⟩

private def gap16Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw90.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def pw159 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_1101111010 : CornerCheck form profiles criticalQ box_1101111010 :=
  cornerCheck_sharp box_1101111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw83,pw158,pw159] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def box_11011110110 : RayRectangle := box_1101111011.half false false

private def pw160 := cornerPower qLo qHi (1376251/1600000:ℚ) (7876042521095,7876042521110) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (1523749/1600000:ℚ) (9255255556071,9255255556078) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (126251/1600000:ℚ) (178635753108,178635753116) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (173749/1600000:ℚ) (296334933543,296334933553) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw145,pw149,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (28860579/32000000:ℚ) (8490288617976,8490288617988) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31139421/32000000:ℚ) (9577119872801,9577119872807) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1860579/32000000:ℚ) (110097099286,110097099292) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (2139421/32000000:ℚ) (137372848530,137372848537) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw145,pw132,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw169.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw82.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_11011110110 : CornerCheck form profiles criticalQ box_11011110110 :=
  cornerCheck_sharp box_11011110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw91,pw113,pw170] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11011110111 : RayRectangle := box_1101111011.half false true

private def pw171 := cornerPower qLo qHi (2887477/3200000:ℚ) (8496906390812,8496906390825) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (3112523/3200000:ℚ) (9570203180008,9570203180014) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (87477/3200000:ℚ) (33288766746,33288766751) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (312523/3200000:ℚ) (250474266941,250474266950) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw132,![pw171,pw172,pw173,pw174]⟩

private def gap20Cap : ℚ := 4*(pw168.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_11011110111 : CornerCheck form profiles criticalQ box_11011110111 :=
  cornerCheck_sharp box_11011110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt30 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw91,pw175,pw158] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1101111011 : CornerCheck form profiles criticalQ box_1101111011 :=
  cornerCheck_split box_1101111011 false check_11011110110 check_11011110111

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw176 := cornerPower qLo qHi (15758753/16000000:ℚ) (9762076458593,9762076458598) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16241247/16000000:ℚ) (10240031372113,10240031372118) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (758753/16000000:ℚ) (79703729776,79703729782) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw176,pw177,pw178,pw178]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_sharp box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw92,pw180,pw170] (by decide +kernel) (gx:=gap14Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def pw181 := cornerPower qLo qHi (985809/1000000:ℚ) (9776013375307,9776013375312) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1014191/1000000:ℚ) (10225853766475,10225853766480) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (14191/1000000:ℚ) (11776328267,11776328271) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw181,pw182,pw183,pw183]⟩

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_sharp box_110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt34 pt33 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw175,pw170] (by decide +kernel) (gx:=gap16Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw184 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (11766267/16000000:ℚ) (6143801436185,6143801436208) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (14233733/16000000:ℚ) (8307723890576,8307723890590) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1766267/16000000:ℚ) (304151553600,304151553610) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (4233733/16000000:ℚ) (1215760902190,1215760902210) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw184,![pw185,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (655467/1000000:ℚ) (5119646175397,5119646175423) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (844533/1000000:ℚ) (7650504963150,7650504963166) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (94533/1000000:ℚ) (237869175899,237869175908) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (594533/1000000:ℚ) (4386088329549,4386088329576) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (11823031/16000000:ℚ) (6190845238054,6190845238077) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (14176969/16000000:ℚ) (8255273578119,8255273578132) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (2176969/16000000:ℚ) (423641131983,423641131995) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (8176969/16000000:ℚ) (3450957703021,3450957703049) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw17,pw184,![pw193,pw194,pw195,pw196]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw28.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw198 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw197,pw180,pw198] (by decide +kernel) (gx:=gap2Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def box_11100010 : RayRectangle := box_1110001.half false false

private def pw199 := cornerPower qLo qHi (11794649/16000000:ℚ) (6167306782140,6167306782163) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (14205351/16000000:ℚ) (8281483409107,8281483409121) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (205351/16000000:ℚ) (10042647635,10042647639) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (6205351/16000000:ℚ) (2228537368835,2228537368860) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw27,pw184,![pw199,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (410319/500000:ℚ) (7310272096239,7310272096257) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (464681/500000:ℚ) (8903777053156,8903777053166) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (27181/500000:ℚ) (98967061626,98967061632) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (152181/500000:ℚ) (1517725401665,1517725401687) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw27,pw74,![pw203,pw204,pw205,pw206]⟩

private def gap23Cap : ℚ := 4*(pw112.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw112 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw207 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw207.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw207 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_sharp box_11100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt23 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw114,pw113,pw208] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half false true

private def pw209 := cornerPower qLo qHi (1315859/1600000:ℚ) (7335333092120,7335333092138) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (1484141/1600000:ℚ) (8876856201822,8876856201833) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (284141/1600000:ℚ) (646173603157,646173603172) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (684141/1600000:ℚ) (2601294175160,2601294175186) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw17,pw74,![pw209,pw210,pw211,pw212]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw113.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_sharp box_11100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw114,pw159,pw53] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 false check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw213 := cornerPower qLo qHi (6607677/8000000:ℚ) (7385549975112,7385549975130) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (7392323/8000000:ℚ) (8823104817973,8823104817983) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3392323/8000000:ℚ) (2567168644689,2567168644716) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (5392323/8000000:ℚ) (5351476146404,5351476146430) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw12,pw74,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt41 pt13 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw114,pw217,pw72] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def pw218 := cornerPower qLo qHi (13116017/16000000:ℚ) (7297753472099,7297753472117) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (14883983/16000000:ℚ) (8917248758227,8917248758237) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (116017/16000000:ℚ) (4062719570,4062719573) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (3883983/16000000:ℚ) (1060467678532,1060467678551) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw112,pw74,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (1806447/2000000:ℚ) (8510147644545,8510147644558) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1943553/2000000:ℚ) (9556375328149,9556375328155) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (68553/2000000:ℚ) (47645768965,47645768970) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (318553/2000000:ℚ) (543801459969,543801459982) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw112,pw132,![pw222,pw223,pw224,pw225]⟩

private def gap26Cap : ℚ := 4*(pw145.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw145 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw226 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_sharp box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt33 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw91,pw226,pw42] (by decide +kernel) (gx:=gap26Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw227 := cornerPower qLo qHi (14465767/16000000:ℚ) (8523396506440,8523396506452) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15534233/16000000:ℚ) (9542554856921,9542554856927) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1534233/16000000:ℚ) (243302041045,243302041054) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3534233/16000000:ℚ) (913150322991,913150323009) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw27,pw132,![pw227,pw228,pw229,pw230]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw146.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_sharp box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw91,pw170,pw103] (by decide +kernel) (gx:=gap27Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw231 := cornerPower qLo qHi (3157427/3200000:ℚ) (9789957628865,9789957628870) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3242573/3200000:ℚ) (10211683411757,10211683411762) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (242573/3200000:ℚ) (167631099326,167631099334) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw112,pw0,![pw231,pw232,pw233,pw233]⟩

private def pw234 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_sharp box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt35 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw226,pw234] (by decide +kernel) (gx:=gap26Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw235 := cornerPower qLo qHi (7900663/8000000:ℚ) (9803909216530,9803909216534) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (8099337/8000000:ℚ) (10197520310594,10197520310598) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (1099337/8000000:ℚ) (430355227779,430355227791) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw235,pw236,pw237,pw237]⟩

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_sharp box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw158,pw116] (by decide +kernel) (gx:=gap27Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw238 := cornerPower qLo qHi (14494149/16000000:ℚ) (8549917042322,8549917042334) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (15505851/16000000:ℚ) (9514936067551,9514936067557) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (3505851/16000000:ℚ) (901554897833,901554897850) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (5505851/16000000:ℚ) (1843715729230,1843715729254) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw17,pw132,![pw238,pw239,pw240,pw241]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_sharp box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt45 pt41 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw91,pw116,pw217] (by decide +kernel) (gx:=gap25Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw242 := cornerPower qLo qHi (3957427/4000000:ℚ) (9831834383243,9831834383248) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (4042573/4000000:ℚ) (10169215879478,10169215879483) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1042573/4000000:ℚ) (1187013264952,1187013264972) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw242,pw243,pw244,pw244]⟩

private def pw245 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_sharp box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw245,pw122] (by decide +kernel) (gx:=gap25Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw246 := cornerPower qLo qHi (14550913/16000000:ℚ) (8603049275971,8603049275983) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (15449087/16000000:ℚ) (9459787179719,9459787179726) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (7449087/16000000:ℚ) (2976909326308,2976909326336) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (9449087/16000000:ℚ) (4339815966129,4339815966156) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw12,pw132,![pw246,pw247,pw248,pw249]⟩

private def pw250 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt48 pt42 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw250,pw91,pw251,pw31] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def box_111011100 : RayRectangle := box_11101110.half false false

private def pw252 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (30323857/32000000:ℚ) (9182617576475,9182617576483) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (31676143/32000000:ℚ) (9840068856146,9840068856150) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (7676143/32000000:ℚ) (1040668188263,1040668188282) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (9676143/32000000:ℚ) (1502086261368,1502086261390) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw17,pw252,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (14522531/16000000:ℚ) (8576467973722,8576467973734) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (15477469/16000000:ℚ) (9487346834323,9487346834329) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (5477469/16000000:ℚ) (1828674762770,1828674762794) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (7477469/16000000:ℚ) (2994906652899,2994906652926) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw257,pw132,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (30380621/32000000:ℚ) (9209876687708,9209876687716) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31619379/32000000:ℚ) (9812135052075,9812135052080) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (11619379/32000000:ℚ) (2007560801930,2007560801955) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (13619379/32000000:ℚ) (2582203858166,2582203858193) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw257,pw252,![pw262,pw263,pw264,pw265]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw42.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw44.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111011100 : CornerCheck form profiles criticalQ box_111011100 :=
  cornerCheck_sharp box_111011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw179,pw13,pw251] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_111011101 : RayRectangle := box_11101110.half false true

private def pw266 := cornerPower qLo qHi (6087477/6400000:ℚ) (9237165608367,9237165608375) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (6312523/6400000:ℚ) (9784230567056,9784230567061) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3112523/6400000:ℚ) (3190067726667,3190067726695) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (3512523/6400000:ℚ) (3863855773707,3863855773735) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw12,pw252,![pw266,pw267,pw268,pw269]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw13.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw270 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private theorem check_111011101 : CornerCheck form profiles criticalQ box_111011101 :=
  cornerCheck_sharp box_111011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt50 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw179,pw28,pw270] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_split box_11101110 false check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def pw271 := cornerPower qLo qHi (1585809/1600000:ℚ) (9859788853614,9859788853618) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1614191/1600000:ℚ) (10140940494262,10140940494266) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (614191/1600000:ℚ) (2192534247489,2192534247515) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw257,pw0,![pw271,pw272,pw273,pw273]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw114.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_sharp box_111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt49 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw208,pw217] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111011111 : RayRectangle := box_11101111.half false true

private def pw274 := cornerPower qLo qHi (1985809/2000000:ℚ) (9887772605863,9887772605867) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2014191/2000000:ℚ) (10112694176129,10112694176133) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (1014191/2000000:ℚ) (3408617922157,3408617922184) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw274,pw275,pw276,pw276]⟩

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_sharp box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw53,pw126] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw277 := cornerPower qLo qHi (6664441/8000000:ℚ) (7486362517151,7486362517168) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7335559/8000000:ℚ) (8715963997619,8715963997630) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (9335559/8000000:ℚ) (12772393090147,12772393090171) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw74,![pw277,pw278,pw278,pw279]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt42 pt14 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw114,pw250,pw280] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw281 := cornerPower qLo qHi (14664441/16000000:ℚ) (8709677702465,8709677702477) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (15335559/16000000:ℚ) (9349844799250,9349844799258) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (17335559/16000000:ℚ) (11354944471579,11354944471592) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw132,![pw281,pw282,pw282,pw283]⟩

private def pw284 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw285 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt50 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw250,pw284,pw284,pw285] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw286 := cornerPower qLo qHi (14607677/16000000:ℚ) (8656302894684,8656302894695) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (15392323/16000000:ℚ) (9404756696608,9404756696615) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (11392323/16000000:ℚ) (5837216994505,5837216994529) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (13392323/16000000:ℚ) (7542917374490,7542917374508) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw74,pw132,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (30550913/32000000:ℚ) (9291832785676,9291832785683) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (31449087/32000000:ℚ) (9728509641720,9728509641724) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (23449087/32000000:ℚ) (6109307137973,6109307137997) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (25449087/32000000:ℚ) (6955549759109,6955549759129) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw74,pw252,![pw290,pw291,pw292,pw293]⟩

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt54 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw179,pw52,pw72] (by decide +kernel) (gx:=gap9Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw294 := cornerPower qLo qHi (30494149/32000000:ℚ) (9264484315364,9264484315372) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (31505851/32000000:ℚ) (9756355422961,9756355422966) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (19505851/32000000:ℚ) (4563065643481,4563065643508) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (21505851/32000000:ℚ) (5326550134721,5326550134747) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw184,pw252,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (7957427/8000000:ℚ) (9915785618268,9915785618271) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (8042573/8000000:ℚ) (10084476946318,10084476946322) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (5042573/8000000:ℚ) (4811866995562,4811866995589) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw184,pw0,![pw298,pw299,pw300,pw300]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw46,pw31] (by decide +kernel) (gx:=gap22Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw301 := cornerPower qLo qHi (3985809/4000000:ℚ) (9943827869159,9943827869162) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (4014191/4000000:ℚ) (10056288826121,10056288826124) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3014191/4000000:ℚ) (6385945245424,6385945245446) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw74,pw0,![pw301,pw302,pw303,pw303]⟩

private def pw304 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw57,pw304] (by decide +kernel) (gx:=gap24Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw305 := cornerPower qLo qHi (30664441/32000000:ℚ) (9346618924445,9346618924452) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (31335559/32000000:ℚ) (9672906255791,9672906255796) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (33335559/32000000:ℚ) (10669532478717,10669532478724) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw252,![pw305,pw306,pw306,pw307]⟩

private def pw308 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt60 pt58 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw284,pw91,pw91,pw308] (by decide +kernel) (gx:=gap10Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def pw309 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (12487477/12800000:ℚ) (9615790711015,9615790711020) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (12712523/12800000:ℚ) (9891898152482,9891898152486) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (9512523/12800000:ℚ) (6247061022719,6247061022742) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (9912523/12800000:ℚ) (6668502697779,6668502697800) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw74,pw309,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (30607677/32000000:ℚ) (9319210996337,9319210996345) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (31392323/32000000:ℚ) (9700693245316,9700693245321) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (27392323/32000000:ℚ) (7815946282509,7815946282525) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (29392323/32000000:ℚ) (8739556986096,8739556986107) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw132,pw252,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (62550913/64000000:ℚ) (9643517087612,9643517087617) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (63449087/64000000:ℚ) (9863910087734,9863910087738) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (55449087/64000000:ℚ) (7966722691188,7966722691203) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (57449087/64000000:ℚ) (8426947003267,8426947003279) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw132,pw309,![pw318,pw319,pw320,pw321]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw114.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_sharp box_1111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw179,pw44,pw250] (by decide +kernel) (gx:=gap15Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def pw322 := cornerPower qLo qHi (7985809/8000000:ℚ) (9971899336922,9971899336925) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (8014191/8000000:ℚ) (10028129836882,10028129836885) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (7014191/8000000:ℚ) (8118559705225,8118559705240) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw132,pw0,![pw322,pw323,pw324,pw324]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw284.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt63 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw197,pw147] (by decide +kernel) (gx:=gap15Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw325 := cornerPower qLo qHi (62664441/64000000:ℚ) (9671272916645,9671272916650) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (63335559/64000000:ℚ) (9835951301660,9835951301664) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (65335559/64000000:ℚ) (10332764675836,10332764675841) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw309,![pw325,pw326,pw326,pw327]⟩

private def pw328 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt64 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw91,pw179,pw179,pw328] (by decide +kernel) (gx:=gap21Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw329 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (25287477/25600000:ℚ) (9807200941759,9807200941763) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (25512523/25600000:ℚ) (9945894870900,9945894870903) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (22312523/25600000:ℚ) (8042508951519,8042508951533) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (22712523/25600000:ℚ) (8272222961493,8272222961507) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw132,pw329,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (126664441/128000000:ℚ) (9835129565424,9835129565428) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (127335559/128000000:ℚ) (9917850466893,9917850466896) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (129335559/128000000:ℚ) (10165879816556,10165879816560) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw329,![pw334,pw335,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw284.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw92] (by decide +kernel) (gx:=gap21Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw338 := cornerPower qLo qHi (126550913/128000000:ℚ) (9821161589593,9821161589597) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (127449087/128000000:ℚ) (9931869015636,9931869015640) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (119449087/128000000:ℚ) (8962065567724,8962065567734) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (121449087/128000000:ℚ) (9201061780491,9201061780499) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw252,pw329,![pw338,pw339,pw340,pw341]⟩

private def pw342 := cornerPower qLo qHi (15985809/16000000:ℚ) (9985946020392,9985946020395) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (16014191/16000000:ℚ) (10014061273056,10014061273059) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (15014191/16000000:ℚ) (9041207409396,9041207409405) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw252,pw0,![pw342,pw343,pw344,pw344]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw91.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt68 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw83,pw83] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw345 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (50887477/51200000:ℚ) (9903427311718,9903427311721) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (51112523/51200000:ℚ) (9972933893750,9972933893753) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (47912523/51200000:ℚ) (9001604388055,9001604388064) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (48312523/51200000:ℚ) (9121005345972,9121005345981) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw252,pw345,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (254664441/256000000:ℚ) (9917438336257,9917438336261) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (255335559/256000000:ℚ) (9958893971319,9958893971322) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (257335559/256000000:ℚ) (10082814008227,10082814008231) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw345,![pw350,pw351,pw351,pw352]⟩

private def pw353 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw91.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt71 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap31Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw354 := cornerPower qLo qHi (254550913/256000000:ℚ) (9910431910156,9910431910159) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (255449087/256000000:ℚ) (9965913020038,9965913020041) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (247449087/256000000:ℚ) (9475786993091,9475786993098) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (249449087/256000000:ℚ) (9597462377524,9597462377530) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw309,pw345,![pw354,pw355,pw356,pw357]⟩

private def pw358 := cornerPower qLo qHi (31985809/32000000:ℚ) (9992972098346,9992972098349) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (32014191/32000000:ℚ) (10007029725014,10007029725017) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (31014191/32000000:ℚ) (9516146482713,9516146482719) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw309,pw0,![pw358,pw359,pw360,pw360]⟩

private def pw361 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw361.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw361 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt73 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw91,pw91] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw362 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (102087477/102400000:ℚ) (9951670421180,9951670421183) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (102312523/102400000:ℚ) (9986463562652,9986463562655) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (99112523/102400000:ℚ) (9495958824347,9495958824353) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (99512523/102400000:ℚ) (9556772510397,9556772510403) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw309,pw362,![pw363,pw364,pw365,pw366]⟩

private def pw367 := cornerPower qLo qHi (510664441/512000000:ℚ) (9958687590886,9958687590889) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (511335559/512000000:ℚ) (9979439174345,9979439174349) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (513335559/512000000:ℚ) (10041375495170,10041375495173) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw362,![pw367,pw368,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw361.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw361 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt75 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap33Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw371 := cornerPower qLo qHi (510550913/512000000:ℚ) (9955178777844,9955178777847) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (511449087/512000000:ℚ) (9982951140476,9982951140479) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (503449087/512000000:ℚ) (9736591397682,9736591397687) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (505449087/512000000:ℚ) (9797968222296,9797968222300) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw329,pw362,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (63985809/64000000:ℚ) (9996485821231,9996485821234) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (64014191/64000000:ℚ) (10003514634607,10003514634610) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (63014191/64000000:ℚ) (9756966245858,9756966245863) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw329,pw0,![pw375,pw376,pw377,pw377]⟩

private def pw378 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw378.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw378 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt77 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw179,pw179] (by decide +kernel) (gx:=gap34Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw379 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (204487477/204800000:ℚ) (9975824408782,9975824408785) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (204712523/204800000:ℚ) (9993230935420,9993230935423) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (201512523/204800000:ℚ) (9746776856841,9746776856846) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (201912523/204800000:ℚ) (9777459301712,9777459301716) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw329,pw379,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (1022664441/1024000000:ℚ) (9979335905414,9979335905417) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1023335559/1024000000:ℚ) (9989717634870,9989717634873) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1025335559/1024000000:ℚ) (10020679866094,10020679866097) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw0,pw379,![pw384,pw385,pw385,pw386]⟩

private def pw387 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw378.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw378 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap35Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half true false

private def pw388 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (2046210329/2048000000:ℚ) (9986153142852,9986153142855) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (2047789671/2048000000:ℚ) (9998372297048,9998372297051) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (2015789671/2048000000:ℚ) (9751871060185,9751871060189) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (2017789671/2048000000:ℚ) (9767210790149,9767210790153) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw329,pw388,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (2046664441/2048000000:ℚ) (9989665980734,9989665980737) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (2047335559/2048000000:ℚ) (9994858329425,9994858329428) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2049335559/2048000000:ℚ) (10010337962141,10010337962144) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw388,![pw393,pw394,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def pw397 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw397.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw397 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt83 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap35Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half true true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half false false

private def pw398 := cornerPower qLo qHi (409287477/409600000:ℚ) (9987909504795,9987909504798) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (409512523/409600000:ℚ) (9996615256251,9996615256254) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (406312523/409600000:ℚ) (9873088804496,9873088804500) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (406712523/409600000:ℚ) (9888498598485,9888498598489) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw345,pw388,![pw398,pw399,pw400,pw401]⟩

private def pw402 := cornerPower qLo qHi (127985809/128000000:ℚ) (9998242853632,9998242853635) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (128014191/128000000:ℚ) (10001757260325,10001757260328) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (127014191/128000000:ℚ) (9878207270061,9878207270065) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw345,pw0,![pw402,pw403,pw404,pw404]⟩

private def pw405 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw405.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw405 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt81 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw179,pw179] (by decide +kernel) (gx:=gap36Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half false true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half true false

private def pw406 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (4094210329/4096000000:ℚ) (9993075686264,9993075686267) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (4095789671/4096000000:ℚ) (9999186136300,9999186136303) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (4063789671/4096000000:ℚ) (9875647914892,9875647914896) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (4065789671/4096000000:ℚ) (9883352439897,9883352439901) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw345,pw406,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (4094664441/4096000000:ℚ) (9994832497440,9994832497443) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (4095335559/4096000000:ℚ) (9997429042717,9997429042720) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (4097335559/4096000000:ℚ) (10005168488277,10005168488280) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw406,![pw411,pw412,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw405.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw405 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half true true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half false false

private def pw415 := cornerPower qLo qHi (818887477/819200000:ℚ) (9993954077605,9993954077608) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (819112523/819200000:ℚ) (9998307575263,9998307575266) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (815912523/819200000:ℚ) (9936469621857,9936469621861) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (816312523/819200000:ℚ) (9944191621145,9944191621148) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw362,pw406,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (255985809/256000000:ℚ) (9999121412570,9999121412573) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (256014191/256000000:ℚ) (10000878615917,10000878615920) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (255014191/256000000:ℚ) (9939034782737,9939034782740) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw362,pw0,![pw419,pw420,pw421,pw421]⟩

private def pw422 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw422.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw422 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw179,pw179] (by decide +kernel) (gx:=gap38Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half false true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half true false

private def pw423 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (8190210329/8192000000:ℚ) (9996537621861,9996537621864) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (8191789671/8192000000:ℚ) (9999593065093,9999593065096) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (8159789671/8192000000:ℚ) (9937752171751,9937752171754) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (8161789671/8192000000:ℚ) (9941613078537,9941613078540) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw362,pw423,![pw424,pw425,pw426,pw427]⟩

private def pw428 := cornerPower qLo qHi (8190664441/8192000000:ℚ) (9997416125496,9997416125499) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (8191335559/8192000000:ℚ) (9998714490860,9998714490863) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (8193335559/8192000000:ℚ) (10002584120931,10002584120934) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw423,![pw428,pw429,pw429,pw430]⟩

private def pw431 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw422.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw422 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt92 pt89 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap39Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half true true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half false false

private def pw432 := cornerPower qLo qHi (1638087477/1638400000:ℚ) (9996976870117,9996976870120) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1638312523/1638400000:ℚ) (9999153774415,9999153774418) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (1635112523/1638400000:ℚ) (9968216131451,9968216131454) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1635512523/1638400000:ℚ) (9972081401625,9972081401629) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw379,pw423,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower qLo qHi (511985809/512000000:ℚ) (9999560702723,9999560702726) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (512014191/512000000:ℚ) (10000439304397,10000439304400) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (511014191/512000000:ℚ) (9969500192093,9969500192096) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw379,pw0,![pw436,pw437,pw438,pw438]⟩

private def pw439 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw439.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw439 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw179,pw179] (by decide +kernel) (gx:=gap40Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half false true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half true false

private def pw440 := cornerPower qLo qHi (8191/8192:ℚ) (9998065300400,9998065300403) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (16382210329/16384000000:ℚ) (9998268755615,9998268755618) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (16383789671/16384000000:ℚ) (9999796531782,9999796531785) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (16351789671/16384000000:ℚ) (9968858154142,9968858154145) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (16353789671/16384000000:ℚ) (9970790766032,9970790766035) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw379,pw440,![pw441,pw442,pw443,pw444]⟩

private def pw445 := cornerPower qLo qHi (16382664441/16384000000:ℚ) (9998708031942,9998708031945) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (16383335559/16384000000:ℚ) (9999357237805,9999357237808) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (16385335559/16384000000:ℚ) (10001292029662,10001292029665) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw0,pw440,![pw445,pw446,pw446,pw447]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw397.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw397 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw448 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (8191/8192:ℚ) pw439.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((8191/8192:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw439 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt96 pt93 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw179,pw179,pw68] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111111111111111111111 : RayRectangle := box_11111111111111111111111.half true true

private def box_1111111111111111111111110 : RayRectangle := box_111111111111111111111111.half false false

private def pw449 := cornerPower qLo qHi (3276487477/3276800000:ℚ) (9998488392888,9998488392891) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (3276712523/3276800000:ℚ) (9999576883903,9999576883906) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (3273512523/3276800000:ℚ) (9984103397803,9984103397806) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (3273912523/3276800000:ℚ) (9986037099895,9986037099898) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw388,pw440,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (1023985809/1024000000:ℚ) (9999780350470,9999780350473) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1024014191/1024000000:ℚ) (10000219651307,10000219651310) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1023014191/1024000000:ℚ) (9984745797948,9984745797951) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw388,pw0,![pw453,pw454,pw455,pw455]⟩

private def pw456 := cornerPower (2-qHi) (2-qLo) (8192/8191:ℚ) (10000506681332,10000506681335) (by decide +kernel)

private def gap49Cap : ℚ := cornerBlendUpper qHi (8191/8192:ℚ) (1:ℚ) pw456.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((8191/8192:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw456 (B:=(8191/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt95 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw179,pw68,pw179,pw179] (by decide +kernel) (gx:=gap41Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111111111111111111111111 : RayRectangle := box_111111111111111111111111.half false true

private theorem check_1111111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111111 :=
  cornerCheck_split box_111111111111111111111111 false check_1111111111111111111111110 check_1111111111111111111111111

private theorem check_11111111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111111 :=
  cornerCheck_split box_11111111111111111111111 true check_111111111111111111111110 check_111111111111111111111111

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_split box_1111111111111111111111 false check_11111111111111111111110 check_11111111111111111111111

private theorem check_111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111 :=
  cornerCheck_split box_111111111111111111111 true check_1111111111111111111110 check_1111111111111111111111

private theorem check_11111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111 :=
  cornerCheck_split box_11111111111111111111 false check_111111111111111111110 check_111111111111111111111

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_split box_1111111111111111111 true check_11111111111111111110 check_11111111111111111111

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_split box_111111111111111111 false check_1111111111111111110 check_1111111111111111111

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 true check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 true check_11111111111111110 check_11111111111111111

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
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(5110809/50000000:ℚ), (43113941/100000000:ℚ), (46664441/100000000:ℚ)], ![(4610809/50000000:ℚ), (43113941/100000000:ℚ), (47664441/100000000:ℚ)], ![(3485809/50000000:ℚ), (46363941/100000000:ℚ), (46664441/100000000:ℚ)], ![(3485809/50000000:ℚ), (45363941/100000000:ℚ), (47664441/100000000:ℚ)], ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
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

end HlawkaHalfThinBandBox00101Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (17/50:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (9/25:ℚ), (7/50:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (33/100:ℚ), (7/50:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (7/20:ℚ), (7/50:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(10592509/50000000:ℚ), (16289027/50000000:ℚ), (180613/390625:ℚ)], ![(10592509/50000000:ℚ), (15289027/50000000:ℚ), (376851/781250:ℚ)], ![(8467509/50000000:ℚ), (18414027/50000000:ℚ), (180613/390625:ℚ)], ![(7467509/50000000:ℚ), (18414027/50000000:ℚ), (376851/781250:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)], ![(17/100:ℚ), (9/25:ℚ), (47/100:ℚ)], ![(3/20:ℚ), (9/25:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(5110809/50000000:ℚ), (43113941/100000000:ℚ), (46664441/100000000:ℚ)], ![(4610809/50000000:ℚ), (43113941/100000000:ℚ), (47664441/100000000:ℚ)], ![(3485809/50000000:ℚ), (46363941/100000000:ℚ), (46664441/100000000:ℚ)], ![(3485809/50000000:ℚ), (45363941/100000000:ℚ), (47664441/100000000:ℚ)], ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (47/100:ℚ), (47/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox011Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox011Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 1 HlawkaHalfThinBandBox00101Chart1.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox00101Chart1.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

