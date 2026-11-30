-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g37
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:46.781144+00:00
-- url     : https://prove2.me/submissions/18290c98-9f9e-41de-9837-4c4fe0503a94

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

namespace HlawkaExplicitHighZeroBox11000Ray0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)],![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)],![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)]⟩,
  ⟨![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)]⟩,
  ⟨![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)]⟩,
  ⟨![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)],![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)]⟩,
  ⟨![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)],![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]⟩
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (5412309/8388608:ℚ) (4993097414628,4993097414655) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (11364907/8388608:ℚ) (16181489376758,16181489376813) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (518045/2097152:ℚ) (1090214194374,1090214194394) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (2627683/2097152:ℚ) (14296709120434,14296709120471) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1566621/2097152:ℚ) (6298529896947,6298529896970) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15768337/33554432:ℚ) (3021268764713,3021268764741) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34563311/33554432:ℚ) (10480723215709,10480723215715) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32545553/33554432:ℚ) (9527658725647,9527658725653) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (1425115/16777216:ℚ) (200775738091,200775738099) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (15352101/16777216:ℚ) (8687531726037,8687531726048) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (9813723/16777216:ℚ) (4274489591473,4274489591501) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(856629/8388608:ℚ), (3392527/8388608:ℚ), (-2043545/4194304:ℚ)]

private def mixed_0000 : ℚ := (442409/4194304:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half true true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (1884013/33554432:ℚ) (104169671527,104169671534) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (35438445/33554432:ℚ) (10904427363664,10904427363673) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (31670419/33554432:ℚ) (9124806221900,9124806221908) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw20,pw21,pw22,pw20]⟩

private def pw23 := cornerPower qLo qHi (7600969/33554432:ℚ) (950359473006,950359473024) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (24378185/33554432:ℚ) (6026827951834,6026827951858) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (25953463/33554432:ℚ) (6655645444754,6655645444775) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (9176247/33554432:ℚ) (1280948627850,1280948627871) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(3459291/16777216:ℚ), (667913/2097152:ℚ), (-2341057/8388608:ℚ)]

private def mixed_0001 : ℚ := (-139233/2097152:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def pw31 := cornerPower qLo qHi (1294197/4194304:ℚ) (1551042924004,1551042924026) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (2900107/4194304:ℚ) (5572066418014,5572066418039) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (5488501/4194304:ℚ) (15314889286171,15314889286217) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw31,pw32,pw31,pw33]⟩

private def pw34 := cornerPower qLo qHi (889845/2097152:ℚ) (2569767448858,2569767448885) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (1207307/2097152:ℚ) (4167798089380,4167798089408) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw34,pw34,pw35,pw35]⟩

private def gap2Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_001 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (1752057/8388608:ℚ), (-976735/2097152:ℚ)]

private def mixed_001 : ℚ := (-610895/4194304:ℚ)

private def form_001 : CornerBilinear := cornerBilinearOf 0 shift_001 mixed_001

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001) (cross:=mixed_001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001) (ps:=profiles) box_001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw36,pw37,pw38] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half false false

private def box_0100000 : RayRectangle := box_010000.half true false

private def box_01000000 : RayRectangle := box_0100000.half true false

private def pw39 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (3242599/33554432:ℚ) (246314665646,246314665656) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (34699879/33554432:ℚ) (10546435291850,10546435291857) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (32408985/33554432:ℚ) (9464369639424,9464369639431) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw39,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (575119/4194304:ℚ) (428876636675,428876636687) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3720847/4194304:ℚ) (8270909606362,8270909606376) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (3619185/4194304:ℚ) (7915612843412,7915612843428) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (473457/4194304:ℚ) (315093349011,315093349021) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw19,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (6089665/33554432:ℚ) (668797678847,668797678862) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (29158337/33554432:ℚ) (8004563776127,8004563776142) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (29561919/33554432:ℚ) (8180873775416,8180873775430) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2298943/33554432:ℚ) (142807916101,142807916109) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw43,pw39,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw53.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw53 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def shift_01000000 : Fin 3 → ℚ := ![(4025447/16777216:ℚ), (1477365/4194304:ℚ), (-415259/524288:ℚ)]

private def mixed_01000000 : ℚ := (-130127/262144:ℚ)

private def form_01000000 : CornerBilinear := cornerBilinearOf 0 shift_01000000 mixed_01000000

private theorem check_01000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000000) (cross:=mixed_01000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000000) (ps:=profiles) box_01000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt9 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw55,pw29,pw56] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01000001 : RayRectangle := box_0100000.half true true

private def pw57 := cornerPower qLo qHi (4686549/33554432:ℚ) (441591537159,441591537171) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (34046677/33554432:ℚ) (10233510338616,10233510338620) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (33062187/33554432:ℚ) (9768484990019,9768484990024) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw57,pw58,pw59,pw57]⟩

private def pw60 := cornerPower qLo qHi (7606437/33554432:ℚ) (951443294610,951443294628) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (28577957/33554432:ℚ) (7753511833168,7753511833184) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (30142299/33554432:ℚ) (8436896479852,8436896479865) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (782171/33554432:ℚ) (25860138564,25860138568) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw43,pw52,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_01000001 : Fin 3 → ℚ := ![(3881591/16777216:ℚ), (355015/1048576:ℚ), (-343331/524288:ℚ)]

private def mixed_01000001 : ℚ := (-36411/131072:ℚ)

private def form_01000001 : CornerBilinear := cornerBilinearOf 0 shift_01000001 mixed_01000001

private theorem check_01000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000001) (cross:=mixed_01000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000001) (ps:=profiles) box_01000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt10 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw55,pw18,pw65] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_0100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100000 :=
  adaptiveCornerCheck_split box_0100000 true check_01000000 check_01000001

private def box_0100001 : RayRectangle := box_010000.half true true

private def box_01000010 : RayRectangle := box_0100001.half false false

private def box_010000100 : RayRectangle := box_01000010.half false false

private def box_0100001000 : RayRectangle := box_010000100.half true false

private def box_01000010000 : RayRectangle := box_0100001000.half true false

private def pw66 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2715653/16777216:ℚ) (557878145461,557878145475) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (16871429/16777216:ℚ) (10089150153065,10089150153068) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (16683003/16777216:ℚ) (9911142214747,9911142214751) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw66,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2689549/16777216:ℚ) (549402617268,549402617282) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16321037/16777216:ℚ) (9572482842195,9572482842201) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (16184819/16777216:ℚ) (9446164139393,9446164139399) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1640973/16777216:ℚ) (251068715098,251068715108) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw70,pw52,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (95907/524288:ℚ) (677239187615,677239187630) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (505507/524288:ℚ) (9438214543595,9438214543602) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (510301/524288:ℚ) (9580473979682,9580473979688) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (63139/524288:ℚ) (349130673245,349130673256) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw70,pw66,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw79.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw56.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01000010000 : Fin 3 → ℚ := ![(4897263/16777216:ℚ), (412799/1048576:ℚ), (-447557/524288:ℚ)]

private def mixed_01000010000 : ℚ := (-14193/32768:ℚ)

private def form_01000010000 : CornerBilinear := cornerBilinearOf 0 shift_01000010000 mixed_01000010000

private theorem check_01000010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000010000) (cross:=mixed_01000010000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000010000) (ps:=profiles) box_01000010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw36,pw18,pw54] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_01000010001 : RayRectangle := box_0100001000.half true true

private def box_010000100010 : RayRectangle := box_01000010001.half false false

private theorem check_010000100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100010 :=
  adaptiveCornerCheck_omitted (r:=box_010000100010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(527515193131,527515193144),
    (2962962962958,2962962963027),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010000100011 : RayRectangle := box_01000010001.half false true

private def pw81 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (2891357/16777216:ℚ) (616160456466,616160456480) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16522845/16777216:ℚ) (9760760741967,9760760741972) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (16507299/16777216:ℚ) (9746208934226,9746208934231) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (2367069/16777216:ℚ) (448719727338,448719727351) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw81,pw66,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3273083/16777216:ℚ) (749984788197,749984788213) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16380283/16777216:ℚ) (9627616333618,9627616333623) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16649861/16777216:ℚ) (9879953699433,9879953699436) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (2748795/16777216:ℚ) (568707625788,568707625802) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw81,pw86,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (6907687/33554432:ℚ) (816684688323,816684688340) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (32073511/33554432:ℚ) (9309564496846,9309564496853) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (32938201/33554432:ℚ) (9710487336904,9710487336909) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (4810535/33554432:ℚ) (460250808370,460250808382) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw70,pw86,![pw91,pw92,pw93,pw94]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw79.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap9Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw65.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_010000100011 : Fin 3 → ℚ := ![(4755393/16777216:ℚ), (199889/524288:ℚ), (-430961/524288:ℚ)]

private def mixed_010000100011 : ℚ := (-6187/16384:ℚ)

private def form_010000100011 : CornerBilinear := cornerBilinearOf 0 shift_010000100011 mixed_010000100011

private theorem check_010000100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010000100011) (cross:=mixed_010000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010000100011) (ps:=profiles) box_010000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw95,pw18,pw18,pw54] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_01000010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010001 :=
  adaptiveCornerCheck_split box_01000010001 false check_010000100010 check_010000100011

private theorem check_0100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001000 :=
  adaptiveCornerCheck_split box_0100001000 true check_01000010000 check_01000010001

private def box_0100001001 : RayRectangle := box_010000100.half true true

private def box_01000010010 : RayRectangle := box_0100001001.half false false

private theorem check_01000010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010010 :=
  adaptiveCornerCheck_omitted (r:=box_01000010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(799522910413,799522910430),
    (3376097236044,3376097236114),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01000010011 : RayRectangle := box_0100001001.half false true

private def box_010000100110 : RayRectangle := box_01000010011.half true false

private def box_0100001001100 : RayRectangle := box_010000100110.half false false

private theorem check_0100001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001001100 :=
  adaptiveCornerCheck_omitted (r:=box_0100001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩,⟨(569926980189,569926980203),
    (3174304101681,3174304101751),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100001001101 : RayRectangle := box_010000100110.half false true

private def pw96 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (420405/2097152:ℚ) (782990234298,782990234314) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (2026037/2097152:ℚ) (9467890821516,9467890821522) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (2069963/2097152:ℚ) (9795294557154,9795294557159) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (322101/2097152:ℚ) (513351152155,513351152168) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw96,pw86,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (7502749/33554432:ℚ) (930968910688,930968910706) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32144285/33554432:ℚ) (9342144844198,9342144844205) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (33391715/33554432:ℚ) (9923248795738,9923248795742) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (5929885/33554432:ℚ) (641199222787,641199222802) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw96,pw101,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (7686731/33554432:ℚ) (967410928778,967410928796) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (31803979/33554432:ℚ) (9185872335426,9185872335434) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (33207733/33554432:ℚ) (9836730389678,9836730389682) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (5589579/33554432:ℚ) (583863708519,583863708533) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw70,pw101,![pw106,pw107,pw108,pw109]⟩

private def pw110 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw79.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw54.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100001001101 : Fin 3 → ℚ := ![(4670373/16777216:ℚ), (97587/262144:ℚ), (-52657/65536:ℚ)]

private def mixed_0100001001101 : ℚ := (-2775/8192:ℚ)

private def form_0100001001101 : CornerBilinear := cornerBilinearOf 0 shift_0100001001101 mixed_0100001001101

private theorem check_0100001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001001101) (cross:=mixed_0100001001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001001101) (ps:=profiles) box_0100001001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw29,pw18,pw54] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_010000100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100110 :=
  adaptiveCornerCheck_split box_010000100110 false check_0100001001100 check_0100001001101

private def box_010000100111 : RayRectangle := box_01000010011.half true true

private theorem check_010000100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100111 :=
  adaptiveCornerCheck_omitted (r:=box_010000100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (3376097236044,3376097236114),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01000010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010011 :=
  adaptiveCornerCheck_split box_01000010011 true check_010000100110 check_010000100111

private theorem check_0100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001001 :=
  adaptiveCornerCheck_split box_0100001001 false check_01000010010 check_01000010011

private theorem check_010000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000100 :=
  adaptiveCornerCheck_split box_010000100 true check_0100001000 check_0100001001

private def box_010000101 : RayRectangle := box_01000010.half false true

private def box_0100001010 : RayRectangle := box_010000101.half true false

private def pw111 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (6088225/33554432:ℚ) (668547037452,668547037467) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (31254049/33554432:ℚ) (8935400971531,8935400971540) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (31660511/33554432:ℚ) (9120282091769,9120282091777) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1893921/33554432:ℚ) (105039291296,105039291302) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw111,pw52,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (7641221/33554432:ℚ) (958348558319,958348558337) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (30709893/33554432:ℚ) (8690084014213,8690084014224) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (32204667/33554432:ℚ) (9369974497305,9369974497312) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (3446917/33554432:ℚ) (271363443838,271363443848) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw111,pw86,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw120.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100001010 : Fin 3 → ℚ := ![(4550601/16777216:ℚ), (388263/1048576:ℚ), (-423059/524288:ℚ)]

private def mixed_0100001010 : ℚ := (-24407/65536:ℚ)

private def form_0100001010 : CornerBilinear := cornerBilinearOf 0 shift_0100001010 mixed_0100001010

private theorem check_0100001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001010) (cross:=mixed_0100001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001010) (ps:=profiles) box_0100001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw18,pw18,pw65] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0100001011 : RayRectangle := box_010000101.half true true

private def pw121 := cornerPower qLo qHi (8474147/33554432:ℚ) (1129122295261,1129122295281) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31542819/33554432:ℚ) (9066605664473,9066605664482) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (33468893/33554432:ℚ) (9959625308325,9959625308328) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (6376995/33554432:ℚ) (719498586406,719498586421) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw70,pw13,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (2307001/8388608:ℚ) (1292418801899,1292418801920) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (7549881/8388608:ℚ) (8462297558665,8462297558678) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (8178759/8388608:ℚ) (9606417722080,9606417722086) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (1258425/8388608:ℚ) (494548321453,494548321466) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw111,pw13,![pw125,pw126,pw127,pw128]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw54.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw129 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0100001011 : Fin 3 → ℚ := ![(2240217/8388608:ℚ), (376011/1048576:ℚ), (-822729/1048576:ℚ)]

private def mixed_0100001011 : ℚ := (-20323/65536:ℚ)

private def form_0100001011 : CornerBilinear := cornerBilinearOf 0 shift_0100001011 mixed_0100001011

private theorem check_0100001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100001011) (cross:=mixed_0100001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100001011) (ps:=profiles) box_0100001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt24 pt23 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw129,pw29,pw18,pw95] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_010000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000101 :=
  adaptiveCornerCheck_split box_010000101 true check_0100001010 check_0100001011

private theorem check_01000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000010 :=
  adaptiveCornerCheck_split box_01000010 false check_010000100 check_010000101

private def box_01000011 : RayRectangle := box_0100001.half false true

private def pw130 := cornerPower qLo qHi (5385883/16777216:ℚ) (1651504188238,1651504188261) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (13774491/16777216:ℚ) (7315717700357,7315717700376) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (15585637/16777216:ℚ) (8897921861516,8897921861526) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1191579/16777216:ℚ) (151187797079,151187797086) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw43,pw13,![pw130,pw131,pw132,pw133]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_01000011 : Fin 3 → ℚ := ![(422517/2097152:ℚ), (302245/1048576:ℚ), (-1221477/2097152:ℚ)]

private def mixed_01000011 : ℚ := (-12775/131072:ℚ)

private def form_01000011 : CornerBilinear := cornerBilinearOf 0 shift_01000011 mixed_01000011

private theorem check_01000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000011) (cross:=mixed_01000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000011) (ps:=profiles) box_01000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt25 pt12 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw79,pw18,pw65] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100001 :=
  adaptiveCornerCheck_split box_0100001 false check_01000010 check_01000011

private theorem check_010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010000 :=
  adaptiveCornerCheck_split box_010000 true check_0100000 check_0100001

private def box_010001 : RayRectangle := box_01000.half false true

private def pw135 := cornerPower qLo qHi (7055011/16777216:ℚ) (2533389230066,2533389230093) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (11249315/16777216:ℚ) (5307137114015,5307137114041) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (13916509/16777216:ℚ) (7435626090175,7435626090192) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (1333597/16777216:ℚ) (180727486802,180727486810) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw135,pw136,pw137,pw138]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw139 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw140 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_010001 : Fin 3 → ℚ := ![(3176213/16777216:ℚ), (1194287/4194304:ℚ), (-2991227/4194304:ℚ)]

private def mixed_010001 : ℚ := (-338239/1048576:ℚ)

private def form_010001 : CornerBilinear := cornerBilinearOf 0 shift_010001 mixed_010001

private theorem check_010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010001) (cross:=mixed_010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010001) (ps:=profiles) box_010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt26 pt5 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw140,pw79,pw129] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_01000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def box_010010 : RayRectangle := box_01001.half false false

private def box_0100100 : RayRectangle := box_010010.half false false

private def box_01001000 : RayRectangle := box_0100100.half true false

private def box_010010000 : RayRectangle := box_01001000.half false false

private def box_0100100000 : RayRectangle := box_010010000.half true false

private def box_01001000000 : RayRectangle := box_0100100000.half true false

private theorem check_01001000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000000 :=
  adaptiveCornerCheck_omitted (r:=box_01001000000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1223172958066,1223172958086),
    (4444444444440,4444444444509),
    (4761456152524,4761456152591)⟩,⟨(1003074095170,1003074095188),
    (3756064194031,3756064194101),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001000001 : RayRectangle := box_0100100000.half true true

private theorem check_01001000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000001 :=
  adaptiveCornerCheck_omitted (r:=box_01001000001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(1223172958066,1223172958086),
    (4110497302741,4110497302810),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100000 :=
  adaptiveCornerCheck_split box_0100100000 true check_01001000000 check_01001000001

private def box_0100100001 : RayRectangle := box_010010000.half true true

private theorem check_0100100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100001 :=
  adaptiveCornerCheck_omitted (r:=box_0100100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010000 :=
  adaptiveCornerCheck_split box_010010000 true check_0100100000 check_0100100001

private def box_010010001 : RayRectangle := box_01001000.half false true

private def box_0100100010 : RayRectangle := box_010010001.half true false

private def box_01001000100 : RayRectangle := box_0100100010.half false false

private def box_010010001000 : RayRectangle := box_01001000100.half true false

private def box_0100100010000 : RayRectangle := box_010010001000.half false false

private def box_01001000100000 : RayRectangle := box_0100100010000.half true false

private theorem check_01001000100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000100000 :=
  adaptiveCornerCheck_omitted (r:=box_01001000100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(1166645387911,1166645387931),
    (4444444444440,4444444444509),
    (4604886430369,4604886430437)⟩,⟨(704262036380,704262036395),
    (3569670374969,3569670375039),
    (3936112789734,3936112789804)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001000100001 : RayRectangle := box_0100100010000.half true true

private theorem check_01001000100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000100001 :=
  adaptiveCornerCheck_omitted (r:=box_01001000100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(1280681587941,1280681587962),
    (4604886430369,4604886430437),
    (4761456152524,4761456152591)⟩,⟨(799522910413,799522910430),
    (3756064194031,3756064194101),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010000 :=
  adaptiveCornerCheck_split box_0100100010000 true check_01001000100000 check_01001000100001

private def box_0100100010001 : RayRectangle := box_010010001000.half false true

private def pw141 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (8661455/33554432:ℚ) (1168933970689,1168933970709) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (31205839/33554432:ℚ) (8913565234334,8913565234343) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33281585/33554432:ℚ) (9871426045825,9871426045829) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (6040015/33554432:ℚ) (660175807272,660175807287) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw141,pw13,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (9458705/33554432:ℚ) (1344003059782,1344003059804) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (30954513/33554432:ℚ) (8800051967539,8800051967550) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (33532911/33554432:ℚ) (9989836341527,9989836341530) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6837265/33554432:ℚ) (803527885351,803527885367) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw141,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8849539/33554432:ℚ) (1209420578253,1209420578273) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (30869635/33554432:ℚ) (8761837587519,8761837587530) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33093501/33554432:ℚ) (9783153076049,9783153076054) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (5703811/33554432:ℚ) (602888508612,602888508627) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw151,pw13,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower qLo qHi (4824533/16777216:ℚ) (1387125906626,1387125906648) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (15310293/16777216:ℚ) (8650063702739,8650063702751) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (16671275/16777216:ℚ) (9900101349359,9900101349363) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (3251669/16777216:ℚ) (742222681068,742222681084) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw151,pw146,![pw156,pw157,pw158,pw159]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw140.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw27.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_0100100010001 : Fin 3 → ℚ := ![(4471549/16777216:ℚ), (23069/65536:ℚ), (-407305/524288:ℚ)]

private def mixed_0100100010001 : ℚ := (-2277/8192:ℚ)

private def form_0100100010001 : CornerBilinear := cornerBilinearOf 0 shift_0100100010001 mixed_0100100010001

private theorem check_0100100010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100100010001) (cross:=mixed_0100100010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100100010001) (ps:=profiles) box_0100100010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw79,pw18,pw95] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_010010001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001000 :=
  adaptiveCornerCheck_split box_010010001000 false check_0100100010000 check_0100100010001

private def box_010010001001 : RayRectangle := box_01001000100.half true true

private def box_0100100010010 : RayRectangle := box_010010001001.half false false

private theorem check_0100100010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010010 :=
  adaptiveCornerCheck_omitted (r:=box_0100100010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(1458978784957,1458978784979),
    (4761456152524,4761456152591),
    (5064145854069,5064145854135)⟩,⟨(950598675321,950598675339),
    (3936112789734,3936112789804),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100100010011 : RayRectangle := box_010010001001.half false true

private def box_01001000100110 : RayRectangle := box_0100100010011.half true false

private def box_010010001001100 : RayRectangle := box_01001000100110.half false false

private theorem check_010010001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001001100 :=
  adaptiveCornerCheck_omitted (r:=box_010010001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8731394494868,8731394494879),
    (9535302314482,9535302314493),
    (9487949407744,9487949407756)⟩,⟨(1398595553510,1398595553531),
    (4761456152524,4761456152591),
    (4914454854596,4914454854663)⟩,⟨(824029114590,824029114607),
    (3846835984695,3846835984765),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010001001101 : RayRectangle := box_01001000100110.half false true

private def box_0100100010011010 : RayRectangle := box_010010001001101.half true false

private def pw161 := cornerPower qLo qHi (117/128:ℚ) (8672578755516,8672578755527) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (9553793/33554432:ℚ) (1365480701839,1365480701860) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (30787457/33554432:ℚ) (8724897335071,8724897335082) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33437823/33554432:ℚ) (9944975095052,9944975095055) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (6670209/33554432:ℚ) (772633878714,772633878730) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw161,pw146,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (37/128:ℚ) (1398595553510,1398595553531) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (9754443/33554432:ℚ) (1411212664555,1411212664576) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (30725963/33554432:ℚ) (8697292549012,8697292549024) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (33499317/33554432:ℚ) (9973978629171,9973978629174) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6870859/33554432:ℚ) (809794348491,809794348508) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw161,pw166,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (9849987/33554432:ℚ) (1433183831643,1433183831665) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (30559363/33554432:ℚ) (8622667820477,8622667820489) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (33403773/33554432:ℚ) (9928928886697,9928928886701) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (6704259/33554432:ℚ) (778894506703,778894506719) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw151,pw166,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-117/128:ℚ) (-29/32:ℚ) pw140.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-117/128:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw140 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (37/128:ℚ) pw129.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((37/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100100010011010 : Fin 3 → ℚ := ![(2220667/8388608:ℚ), (45555/131072:ℚ), (-101285/131072:ℚ)]

private def mixed_0100100010011010 : ℚ := (-271/1024:ℚ)

private def form_0100100010011010 : CornerBilinear := cornerBilinearOf 0 shift_0100100010011010 mixed_0100100010011010

private theorem check_0100100010011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100100010011010) (cross:=mixed_0100100010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100100010011010) (ps:=profiles) box_0100100010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw79,pw18,pw95] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0100100010011011 : RayRectangle := box_010010001001101.half true true

private theorem check_0100100010011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010011011 :=
  adaptiveCornerCheck_omitted (r:=box_0100100010011011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8613909862781,8613909862792),
    (9487949407744,9487949407756),
    (9440428223900,9440428223913)⟩,⟨(1428669427609,1428669427630),
    (4838384617552,4838384617619),
    (4914454854596,4914454854663)⟩,⟨(799522910413,799522910430),
    (3846835984695,3846835984765),
    (4023975367341,4023975367411)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001001101 :=
  adaptiveCornerCheck_split box_010010001001101 true check_0100100010011010 check_0100100010011011

private theorem check_01001000100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000100110 :=
  adaptiveCornerCheck_split box_01001000100110 false check_010010001001100 check_010010001001101

private def box_01001000100111 : RayRectangle := box_0100100010011.half true true

private theorem check_01001000100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000100111 :=
  adaptiveCornerCheck_omitted (r:=box_01001000100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8672578755516,8672578755527),
    (9535302314482,9535302314493),
    (9440428223900,9440428223913)⟩,⟨(1520298809160,1520298809182),
    (4914454854596,4914454854663),
    (5064145854069,5064145854135)⟩,⟨(899171284973,899171284991),
    (3936112789734,3936112789804),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010011 :=
  adaptiveCornerCheck_split box_0100100010011 true check_01001000100110 check_01001000100111

private theorem check_010010001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001001 :=
  adaptiveCornerCheck_split box_010010001001 false check_0100100010010 check_0100100010011

private theorem check_01001000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000100 :=
  adaptiveCornerCheck_split box_01001000100 true check_010010001000 check_010010001001

private def box_01001000101 : RayRectangle := box_0100100010.half false true

private def box_010010001010 : RayRectangle := box_01001000101.half true false

private def pw176 := cornerPower qLo qHi (626999/2097152:ℚ) (1475381087027,1475381087049) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1872183/2097152:ℚ) (8353923495623,8353923495636) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (2059977/2097152:ℚ) (9720503126898,9720503126903) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (364855/2097152:ℚ) (625468949185,625468949199) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw111,pw146,![pw176,pw177,pw178,pw179]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw120.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010001010 : Fin 3 → ℚ := ![(68461/262144:ℚ), (181447/524288:ℚ), (-50547/65536:ℚ)]

private def mixed_010010001010 : ℚ := (-4453/16384:ℚ)

private def form_010010001010 : CornerBilinear := cornerBilinearOf 0 shift_010010001010 mixed_010010001010

private theorem check_010010001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010001010) (cross:=mixed_010010001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010001010) (ps:=profiles) box_010010001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt25 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw79,pw18,pw95] (by decide +kernel) (gx:=gap23Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_010010001011 : RayRectangle := box_01001000101.half true true

private def box_0100100010110 : RayRectangle := box_010010001011.half false false

private def box_01001000101100 : RayRectangle := box_0100100010110.half true false

private def pw180 := cornerPower qLo qHi (19/64:ℚ) (1458978784957,1458978784979) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1256413/4194304:ℚ) (1479887053819,1479887053841) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (3812317/4194304:ℚ) (8595480915412,8595480915423) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (4183075/4194304:ℚ) (9957600587087,9957600587090) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (863197/4194304:ℚ) (816289148545,816289148562) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw151,pw180,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (9840161/33554432:ℚ) (1430918481989,1430918482011) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30287393/33554432:ℚ) (8501355752143,8501355752155) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33151455/33554432:ℚ) (9810321276774,9810321276778) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6170145/33554432:ℚ) (682860768634,682860768649) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw185,pw146,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (1280433/4194304:ℚ) (1524979464185,1524979464208) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (3770801/4194304:ℚ) (8447594566478,8447594566490) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (4159055/4194304:ℚ) (9867127280956,9867127280960) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (821681/4194304:ℚ) (754944876348,754944876364) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw185,pw180,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-57/64:ℚ) pw194.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (19/64:ℚ) pw129.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((19/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001000101100 : Fin 3 → ℚ := ![(274799/1048576:ℚ), (90219/262144:ℚ), (-25233/32768:ℚ)]

private def mixed_01001000101100 : ℚ := (-1065/4096:ℚ)

private def form_01001000101100 : CornerBilinear := cornerBilinearOf 0 shift_01001000101100 mixed_01001000101100

private theorem check_01001000101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001000101100) (cross:=mixed_01001000101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001000101100) (ps:=profiles) box_01001000101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw79,pw18,pw95] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_01001000101101 : RayRectangle := box_0100100010110.half true true

private def box_010010001011010 : RayRectangle := box_01001000101101.half false false

private def box_0100100010110100 : RayRectangle := box_010010001011010.half true false

private def pw195 := cornerPower qLo qHi (39/128:ℚ) (1520298809160,1520298809182) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (10253009/33554432:ℚ) (1527232304476,1527232304498) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (30438097/33554432:ℚ) (8568498825477,8568498825489) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (33525039/33554432:ℚ) (9986119608448,9986119608451) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (7107281/33554432:ℚ) (854400952981,854400952998) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw151,pw195,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (115/128:ℚ) (8438786884725,8438786884738) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (5073647/16777216:ℚ) (1502349700810,1502349700832) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (15166191/16777216:ℚ) (8521379263090,8521379263102) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (16684305/16777216:ℚ) (9912368211638,9912368211642) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3369711/16777216:ℚ) (785379327764,785379327780) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw200,pw180,![pw201,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (2587315/8388608:ℚ) (1550018261341,1550018261363) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (7568051/8388608:ℚ) (8494599423593,8494599423606) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (8357197/8388608:ℚ) (9940716380525,9940716380529) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (1735347/8388608:ℚ) (823008841769,823008841786) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw200,pw195,![pw205,pw206,pw207,pw208]⟩

private def pw209 := cornerPower (2-qHi) (2-qLo) (128/115:ℚ) (10454524334166,10454524334181) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-115/128:ℚ) pw209.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-115/128:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw209 (B:=(115/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw210 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (19/64:ℚ) (39/128:ℚ) pw210.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((19/64:ℚ):ℝ) ((39/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw210 (B:=(19/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100100010110100 : Fin 3 → ℚ := ![(2203175/8388608:ℚ), (5625/16384:ℚ), (-100909/131072:ℚ)]

private def mixed_0100100010110100 : ℚ := (-261/1024:ℚ)

private def form_0100100010110100 : CornerBilinear := cornerBilinearOf 0 shift_0100100010110100 mixed_0100100010110100

private theorem check_0100100010110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100100010110100) (cross:=mixed_0100100010110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100100010110100) (ps:=profiles) box_0100100010110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt39 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw160,pw79,pw18,pw95] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_0100100010110101 : RayRectangle := box_010010001011010.half true true

private def box_01001000101101010 : RayRectangle := box_0100100010110101.half false false

private theorem check_01001000101101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000101101010 :=
  adaptiveCornerCheck_omitted (r:=box_01001000101101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8526182432997,8526182433010),
    (9440428223900,9440428223913),
    (9416603887090,9416603887104)⟩,⟨(1551306964695,1551306964718),
    (4989698655708,4989698655774),
    (5064145854069,5064145854135)⟩,⟨(861297734212,861297734230),
    (3980216100666,3980216100736),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001000101101011 : RayRectangle := box_0100100010110101.half false true

private theorem check_01001000101101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000101101011 :=
  adaptiveCornerCheck_omitted (r:=box_01001000101101011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8467881803248,8467881803261),
    (9416603887090,9416603887104),
    (9392736706477,9392736706490)⟩,⟨(1551306964695,1551306964718),
    (4989698655708,4989698655774),
    (5064145854069,5064145854135)⟩,⟨(836384343840,836384343857),
    (3936112789734,3936112789804),
    (4067399571708,4067399571778)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100010110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010110101 :=
  adaptiveCornerCheck_split box_0100100010110101 false check_01001000101101010 check_01001000101101011

private theorem check_010010001011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001011010 :=
  adaptiveCornerCheck_split box_010010001011010 true check_0100100010110100 check_0100100010110101

private def box_010010001011011 : RayRectangle := box_01001000101101.half false true

private def pw211 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (10551601/33554432:ℚ) (1598324158469,1598324158492) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (30212401/33554432:ℚ) (8468017295370,8468017295383) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (33488591/33554432:ℚ) (9968917486380,9968917486383) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (7143729/33554432:ℚ) (861356021136,861356021153) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw200,pw211,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (10648285/33554432:ℚ) (1621598692177,1621598692200) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (30046941/33554432:ℚ) (8394631539475,8394631539488) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (33391907/33554432:ℚ) (9923339230647,9923339230651) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6978269/33554432:ℚ) (829950348363,829950348380) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw185,pw211,![pw216,pw217,pw218,pw219]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-115/128:ℚ) (-57/64:ℚ) pw194.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-115/128:ℚ):ℝ) ((-57/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw194 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (19/64:ℚ) (5/16:ℚ) pw210.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((19/64:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw210 (B:=(19/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010001011011 : Fin 3 → ℚ := ![(4375295/16777216:ℚ), (11167/32768:ℚ), (-201273/262144:ℚ)]

private def mixed_010010001011011 : ℚ := (-257/1024:ℚ)

private def form_010010001011011 : CornerBilinear := cornerBilinearOf 0 shift_010010001011011 mixed_010010001011011

private theorem check_010010001011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010001011011) (cross:=mixed_010010001011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010001011011) (ps:=profiles) box_010010001011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt38 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw140,pw18,pw95] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_01001000101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000101101 :=
  adaptiveCornerCheck_split box_01001000101101 false check_010010001011010 check_010010001011011

private theorem check_0100100010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010110 :=
  adaptiveCornerCheck_split box_0100100010110 true check_01001000101100 check_01001000101101

private def box_0100100010111 : RayRectangle := box_010010001011.half false true

private def pw220 := cornerPower qLo qHi (169409/524288:ℚ) (1668646715721,1668646715744) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (464321/524288:ℚ) (8248798703333,8248798703347) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (518719/524288:ℚ) (9832168701844,9832168701848) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (103873/524288:ℚ) (768537007008,768537007024) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw111,pw211,![pw220,pw221,pw222,pw223]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw120.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (5/16:ℚ) pw129.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw129 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100100010111 : Fin 3 → ℚ := ![(542143/2097152:ℚ), (88933/262144:ℚ), (-25107/32768:ℚ)]

private def mixed_0100100010111 : ℚ := (-517/2048:ℚ)

private def form_0100100010111 : CornerBilinear := cornerBilinearOf 0 shift_0100100010111 mixed_0100100010111

private theorem check_0100100010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100100010111) (cross:=mixed_0100100010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100100010111) (ps:=profiles) box_0100100010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw140,pw18,pw95] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_010010001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001011 :=
  adaptiveCornerCheck_split box_010010001011 false check_0100100010110 check_0100100010111

private theorem check_01001000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000101 :=
  adaptiveCornerCheck_split box_01001000101 true check_010010001010 check_010010001011

private theorem check_0100100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100010 :=
  adaptiveCornerCheck_split box_0100100010 false check_01001000100 check_01001000101

private def box_0100100011 : RayRectangle := box_010010001.half true true

private def box_01001000110 : RayRectangle := box_0100100011.half false false

private def box_010010001100 : RayRectangle := box_01001000110.half true false

private theorem check_010010001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001100 :=
  adaptiveCornerCheck_omitted (r:=box_010010001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(1709780940572,1709780940595),
    (5064145854069,5064145854135),
    (5354505562457,5354505562521)⟩,⟨(1111111111109,1111111111128),
    (4110497302741,4110497302810),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010001101 : RayRectangle := box_01001000110.half true true

private theorem check_010010001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001101 :=
  adaptiveCornerCheck_omitted (r:=box_010010001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01001000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000110 :=
  adaptiveCornerCheck_split box_01001000110 true check_010010001100 check_010010001101

private def box_01001000111 : RayRectangle := box_0100100011.half false true

private def box_010010001110 : RayRectangle := box_01001000111.half true false

private def box_0100100011100 : RayRectangle := box_010010001110.half false false

private def box_01001000111000 : RayRectangle := box_0100100011100.half true false

private def box_010010001110000 : RayRectangle := box_01001000111000.half false false

private theorem check_010010001110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001110000 :=
  adaptiveCornerCheck_omitted (r:=box_010010001110000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8497013663742,8497013663754),
    (9440428223900,9440428223913),
    (9392736706477,9392736706490)⟩,⟨(1645709407092,1645709407115),
    (5064145854069,5064145854135),
    (5210760961746,5210760961811)⟩,⟨(924753033118,924753033136),
    (4023975367341,4023975367411),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010001110001 : RayRectangle := box_01001000111000.half false true

private def box_0100100011100010 : RayRectangle := box_010010001110001.half true false

private def pw224 := cornerPower qLo qHi (41/128:ℚ) (1645709407092,1645709407115) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (5377155/16777216:ℚ) (1647264337636,1647264337659) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (15076483/16777216:ℚ) (8441629219136,8441629219149) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (16774013/16777216:ℚ) (9996974258773,9996974258776) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (3673219/16777216:ℚ) (900415401999,900415402017) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw200,pw224,![pw225,pw226,pw227,pw228]⟩

private def pw229 := cornerPower qLo qHi (2712811/8388608:ℚ) (1670859222755,1670859222778) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7496939/8388608:ℚ) (8368438754731,8368438754744) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (8362773/8388608:ℚ) (9951230757282,9951230757285) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (1795307/8388608:ℚ) (868533338967,868533338984) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw185,pw224,![pw229,pw230,pw231,pw232]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (41/128:ℚ) pw160.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((41/128:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100100011100010 : Fin 3 → ℚ := ![(4365315/16777216:ℚ), (11097/32768:ℚ), (-100387/131072:ℚ)]

private def mixed_0100100011100010 : ℚ := (-125/512:ℚ)

private def form_0100100011100010 : CornerBilinear := cornerBilinearOf 0 shift_0100100011100010 mixed_0100100011100010

private theorem check_0100100011100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100100011100010) (cross:=mixed_0100100011100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100100011100010) (ps:=profiles) box_0100100011100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw140,pw18,pw27] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_0100100011100011 : RayRectangle := box_010010001110001.half true true

private theorem check_0100100011100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011100011 :=
  adaptiveCornerCheck_omitted (r:=box_0100100011100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8380708006932,8380708006945),
    (9392736706477,9392736706490),
    (9344872755736,9344872755750)⟩,⟨(1677632282474,1677632282497),
    (5137824490438,5137824490504),
    (5210760961746,5210760961811)⟩,⟨(899171284973,899171284991),
    (4023975367341,4023975367411),
    (4195745877285,4195745877355)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010001110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001110001 :=
  adaptiveCornerCheck_split box_010010001110001 true check_0100100011100010 check_0100100011100011

private theorem check_01001000111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111000 :=
  adaptiveCornerCheck_split box_01001000111000 false check_010010001110000 check_010010001110001

private def box_01001000111001 : RayRectangle := box_0100100011100.half true true

private theorem check_01001000111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111001 :=
  adaptiveCornerCheck_omitted (r:=box_01001000111001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(1774751145532,1774751145556),
    (5210760961746,5210760961811),
    (5354505562457,5354505562521)⟩,⟨(1003074095170,1003074095188),
    (4110497302741,4110497302810),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011100 :=
  adaptiveCornerCheck_split box_0100100011100 true check_01001000111000 check_01001000111001

private def box_0100100011101 : RayRectangle := box_010010001110.half false true

private def box_01001000111010 : RayRectangle := box_0100100011101.half true false

private def pw233 := cornerPower qLo qHi (21/64:ℚ) (1709780940572,1709780940595) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (11054559/33554432:ℚ) (1720749523826,1720749523850) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (29928927/33554432:ℚ) (8342433470646,8342433470659) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (33509921/33554432:ℚ) (9978983137266,9978983137269) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (7384543/33554432:ℚ) (907828930063,907828930080) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw185,pw233,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (5624719/16777216:ℚ) (1769076362292,1769076362316) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (14799759/16777216:ℚ) (8197371492577,8197371492591) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (16657521/16777216:ℚ) (9887158973245,9887158973249) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (3527567/16777216:ℚ) (844486411767,844486411784) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw111,pw233,![pw238,pw239,pw240,pw241]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (21/64:ℚ) pw160.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((21/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001000111010 : Fin 3 → ℚ := ![(270559/1048576:ℚ), (88013/262144:ℚ), (-100223/131072:ℚ)]

private def mixed_01001000111010 : ℚ := (-247/1024:ℚ)

private def form_01001000111010 : CornerBilinear := cornerBilinearOf 0 shift_01001000111010 mixed_01001000111010

private theorem check_01001000111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001000111010) (cross:=mixed_01001000111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001000111010) (ps:=profiles) box_01001000111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt47 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw140,pw18,pw27] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_01001000111011 : RayRectangle := box_0100100011101.half true true

private def box_010010001110110 : RayRectangle := box_01001000111011.half false false

private def box_0100100011101100 : RayRectangle := box_010010001110110.half true false

private def box_01001000111011000 : RayRectangle := box_0100100011101100.half false false

private theorem check_01001000111011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111011000 :=
  adaptiveCornerCheck_omitted (r:=box_01001000111011000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8293867591115,8293867591129),
    (9344872755736,9344872755750),
    (9320875449554,9320875449569)⟩,⟨(1742154261864,1742154261888),
    (5210760961746,5210760961811),
    (5282980154145,5282980154210)⟩,⟨(911929051815,911929051833),
    (4067399571708,4067399571778),
    (4195745877285,4195745877355)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001000111011001 : RayRectangle := box_0100100011101100.half false true

private def pw242 := cornerPower qLo qHi (227/256:ℚ) (8264995027534,8264995027548) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (5551607/16777216:ℚ) (1732768876497,1732768876520) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (14923255/16777216:ℚ) (8306051406637,8306051406650) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (16730633/16777216:ℚ) (9956028266881,9956028266884) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (3651063/16777216:ℚ) (891822517989,891822518006) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw242,pw233,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (43/128:ℚ) (1774751145532,1774751145556) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (11306999/33554432:ℚ) (1783444883734,1783444883757) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (29788151/33554432:ℚ) (8280324984882,8280324984895) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (33519625/33554432:ℚ) (9983563706431,9983563706434) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (7505911/33554432:ℚ) (931590851626,931590851644) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw242,pw247,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (113/128:ℚ) (8207361466354,8207361466368) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (11151913/33554432:ℚ) (1744829989747,1744829989771) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (29764137/33554432:ℚ) (8269747439213,8269747439226) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (33412567/33554432:ℚ) (9933072180852,9933072180856) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (7219753/33554432:ℚ) (875929899517,875929899534) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw252,pw233,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (5677909/16777216:ℚ) (1795664792680,1795664792704) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (14852949/16777216:ℚ) (8244115399348,8244115399361) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (16735403/16777216:ℚ) (9960527591530,9960527591534) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (3711829/16777216:ℚ) (915462268776,915462268793) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw252,pw247,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw262 := cornerPower (2-qHi) (2-qLo) (128/113:ℚ) (10530927266406,10530927266423) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-227/256:ℚ) (-113/128:ℚ) pw262.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-227/256:ℚ):ℝ) ((-113/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw262 (B:=(113/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (21/64:ℚ) (43/128:ℚ) pw263.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((21/64:ℚ):ℝ) ((43/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw263 (B:=(21/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001000111011001 : Fin 3 → ℚ := ![(4322379/16777216:ℚ), (21877/65536:ℚ), (-99953/131072:ℚ)]

private def mixed_01001000111011001 : ℚ := (-15/64:ℚ)

private def form_01001000111011001 : CornerBilinear := cornerBilinearOf 0 shift_01001000111011001 mixed_01001000111011001

private theorem check_01001000111011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001000111011001) (cross:=mixed_01001000111011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001000111011001) (ps:=profiles) box_01001000111011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw140,pw18,pw27] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_0100100011101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011101100 :=
  adaptiveCornerCheck_split box_0100100011101100 false check_01001000111011000 check_01001000111011001

private def box_0100100011101101 : RayRectangle := box_010010001110110.half true true

private theorem check_0100100011101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011101101 :=
  adaptiveCornerCheck_omitted (r:=box_0100100011101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8264995027534,8264995027548),
    (9344872755736,9344872755750),
    (9296834227374,9296834227390)⟩,⟨(1807570508933,1807570508957),
    (5282980154145,5282980154210),
    (5354505562457,5354505562521)⟩,⟨(950598675321,950598675339),
    (4110497302741,4110497302810),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010001110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001110110 :=
  adaptiveCornerCheck_split box_010010001110110 true check_0100100011101100 check_0100100011101101

private def box_010010001110111 : RayRectangle := box_01001000111011.half false true

private def pw264 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (11560061/33554432:ℚ) (1847121976486,1847121976510) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (29647997/33554432:ℚ) (8218661242873,8218661242887) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (33528707/33554432:ℚ) (9987851376356,9987851376360) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (7627901/33554432:ℚ) (955702116101,955702116119) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw252,pw264,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (728629/2097152:ℚ) (1872002991209,1872002991233) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1842741/2097152:ℚ) (8146660423765,8146660423780) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2089419/2097152:ℚ) (9941619445147,9941619445150) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (466485/2097152:ℚ) (923312684085,923312684103) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw111,pw264,![pw269,pw270,pw271,pw272]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-113/128:ℚ) (-7/8:ℚ) pw120.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-113/128:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (21/64:ℚ) (11/32:ℚ) pw263.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((21/64:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw263 (B:=(21/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw273 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_010010001110111 : Fin 3 → ℚ := ![(1077595/4194304:ℚ), (43585/131072:ℚ), (-100009/131072:ℚ)]

private def mixed_010010001110111 : ℚ := (-239/1024:ℚ)

private def form_010010001110111 : CornerBilinear := cornerBilinearOf 0 shift_010010001110111 mixed_010010001110111

private theorem check_010010001110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010001110111) (cross:=mixed_010010001110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010001110111) (ps:=profiles) box_010010001110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt48 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw140,pw18,pw27] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_01001000111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111011 :=
  adaptiveCornerCheck_split box_01001000111011 false check_010010001110110 check_010010001110111

private theorem check_0100100011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011101 :=
  adaptiveCornerCheck_split box_0100100011101 true check_01001000111010 check_01001000111011

private theorem check_010010001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001110 :=
  adaptiveCornerCheck_split box_010010001110 false check_0100100011100 check_0100100011101

private def box_010010001111 : RayRectangle := box_01001000111.half true true

private def box_0100100011110 : RayRectangle := box_010010001111.half false false

private theorem check_0100100011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011110 :=
  adaptiveCornerCheck_omitted (r:=box_0100100011110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(1974967839573,1974967839597),
    (5354505562457,5354505562521),
    (5634096291049,5634096291111)⟩,⟨(1166645387911,1166645387931),
    (4279782806063,4279782806133),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100100011111 : RayRectangle := box_010010001111.half false true

private def box_01001000111110 : RayRectangle := box_0100100011111.half true false

private def box_010010001111100 : RayRectangle := box_01001000111110.half false false

private theorem check_010010001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001111100 :=
  adaptiveCornerCheck_omitted (r:=box_010010001111100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8264995027534,8264995027548),
    (9344872755736,9344872755750),
    (9296834227374,9296834227390)⟩,⟨(1907352913248,1907352913272),
    (5354505562457,5354505562521),
    (5495562684031,5495562684094)⟩,⟨(1029700211990,1029700212009),
    (4195745877285,4195745877355),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010001111101 : RayRectangle := box_01001000111110.half false true

private def box_0100100011111010 : RayRectangle := box_010010001111101.half true false

private def box_01001000111110100 : RayRectangle := box_0100100011111010.half false false

private theorem check_01001000111110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111110100 :=
  adaptiveCornerCheck_omitted (r:=box_01001000111110100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8178600536941,8178600536955),
    (9296834227374,9296834227390),
    (9272748813974,9272748813990)⟩,⟨(1873872432224,1873872432248),
    (5354505562457,5354505562521),
    (5425359397686,5425359397749)⟩,⟨(963619861722,963619861740),
    (4153276780323,4153276780393),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001000111110101 : RayRectangle := box_0100100011111010.half false true

private def pw274 := cornerPower qLo qHi (225/256:ℚ) (8149876887282,8149876887296) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (11609041/33554432:ℚ) (1859541666915,1859541666939) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (29565905/33554432:ℚ) (8182622174143,8182622174157) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (33479727/33554432:ℚ) (9964735657660,9964735657663) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (7545809/33554432:ℚ) (939451639904,939451639922) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw274,pw264,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (45/128:ℚ) (1907352913248,1907352913272) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (11813733/33554432:ℚ) (1911776228939,1911776228963) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (29508453/33554432:ℚ) (8157435054857,8157435054871) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (33537179/33554432:ℚ) (9991851673923,9991851673926) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (7750501/33554432:ℚ) (980162274847,980162274866) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw274,pw279,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (1482859/4194304:ℚ) (1924395170733,1924395170757) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (3678315/4194304:ℚ) (8121564998328,8121564998342) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (4186005/4194304:ℚ) (9968657518539,9968657518543) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (958571/4194304:ℚ) (963790370557,963790370575) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw111,pw279,![pw284,pw285,pw286,pw287]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-225/256:ℚ) (-7/8:ℚ) pw120.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-225/256:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (45/128:ℚ) pw134.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((45/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001000111110101 : Fin 3 → ℚ := ![(268303/1048576:ℚ), (21617/65536:ℚ), (-12465/16384:ℚ)]

private def mixed_01001000111110101 : ℚ := (-29/128:ℚ)

private def form_01001000111110101 : CornerBilinear := cornerBilinearOf 0 shift_01001000111110101 mixed_01001000111110101

private theorem check_01001000111110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001000111110101) (cross:=mixed_01001000111110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001000111110101) (ps:=profiles) box_01001000111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw140,pw18,pw27] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_0100100011111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011111010 :=
  adaptiveCornerCheck_split box_0100100011111010 false check_01001000111110100 check_01001000111110101

private def box_0100100011111011 : RayRectangle := box_010010001111101.half true true

private theorem check_0100100011111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011111011 :=
  adaptiveCornerCheck_omitted (r:=box_0100100011111011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8149876887282,8149876887296),
    (9296834227374,9296834227390),
    (9248618931175,9248618931191)⟩,⟨(1941051715357,1941051715381),
    (5425359397686,5425359397749),
    (5495562684031,5495562684094)⟩,⟨(1003074095170,1003074095188),
    (4195745877285,4195745877355),
    (4362664867607,4362664867675)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001111101 :=
  adaptiveCornerCheck_split box_010010001111101 true check_0100100011111010 check_0100100011111011

private theorem check_01001000111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111110 :=
  adaptiveCornerCheck_split box_01001000111110 false check_010010001111100 check_010010001111101

private def box_01001000111111 : RayRectangle := box_0100100011111.half true true

private theorem check_01001000111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111111 :=
  adaptiveCornerCheck_omitted (r:=box_01001000111111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8207361466354,8207361466368),
    (9344872755736,9344872755750),
    (9248618931175,9248618931191)⟩,⟨(2043448135087,2043448135112),
    (5495562684031,5495562684094),
    (5634096291049,5634096291111)⟩,⟨(1111111111109,1111111111128),
    (4279782806063,4279782806133),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011111 :=
  adaptiveCornerCheck_split box_0100100011111 true check_01001000111110 check_01001000111111

private theorem check_010010001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001111 :=
  adaptiveCornerCheck_split box_010010001111 false check_0100100011110 check_0100100011111

private theorem check_01001000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000111 :=
  adaptiveCornerCheck_split box_01001000111 true check_010010001110 check_010010001111

private theorem check_0100100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100011 :=
  adaptiveCornerCheck_split box_0100100011 false check_01001000110 check_01001000111

private theorem check_010010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010001 :=
  adaptiveCornerCheck_split box_010010001 true check_0100100010 check_0100100011

private theorem check_01001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001000 :=
  adaptiveCornerCheck_split box_01001000 false check_010010000 check_010010001

private def box_01001001 : RayRectangle := box_0100100.half true true

private def box_010010010 : RayRectangle := box_01001001.half false false

private theorem check_010010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010010 :=
  adaptiveCornerCheck_omitted (r:=box_010010010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010011 : RayRectangle := box_01001001.half false true

private def box_0100100110 : RayRectangle := box_010010011.half true false

private def box_01001001100 : RayRectangle := box_0100100110.half true false

private theorem check_01001001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001001100 :=
  adaptiveCornerCheck_omitted (r:=box_01001001100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2254005459782,2254005459808),
    (5634096291049,5634096291111),
    (5904169184603,5904169184663)⟩,⟨(1458978784957,1458978784979),
    (4444444444440,4444444444509),
    (5354505562457,5354505562521)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01001001101 : RayRectangle := box_0100100110.half true true

private theorem check_01001001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001001101 :=
  adaptiveCornerCheck_omitted (r:=box_01001001101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1709780940572,1709780940595),
    (4761456152524,4761456152591),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100110 :=
  adaptiveCornerCheck_split box_0100100110 true check_01001001100 check_01001001101

private def box_0100100111 : RayRectangle := box_010010011.half true true

private theorem check_0100100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100111 :=
  adaptiveCornerCheck_omitted (r:=box_0100100111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(2112786109142,2112786109167),
    (5064145854069,5064145854135),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010011 :=
  adaptiveCornerCheck_split box_010010011 true check_0100100110 check_0100100111

private theorem check_01001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001001 :=
  adaptiveCornerCheck_split box_01001001 false check_010010010 check_010010011

private theorem check_0100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100100 :=
  adaptiveCornerCheck_split box_0100100 true check_01001000 check_01001001

private def box_0100101 : RayRectangle := box_010010.half false true

private def box_01001010 : RayRectangle := box_0100101.half true false

private def box_010010100 : RayRectangle := box_01001010.half false false

private def box_0100101000 : RayRectangle := box_010010100.half true false

private def pw288 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (9993977/33554432:ℚ) (1466531597763,1466531597785) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (28868345/33554432:ℚ) (7878754391208,7878754391224) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (31949063/33554432:ℚ) (9252377621293,9252377621301) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (3702521/33554432:ℚ) (303942130830,303942130840) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw288,pw13,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (2906171/8388608:ℚ) (1863514677314,1863514677338) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (7100475/8388608:ℚ) (7677940749027,7677940749043) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (8103877/8388608:ℚ) (9467389022376,9467389022382) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1333307/8388608:ℚ) (541995603045,541995603059) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw288,pw211,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw297.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw27.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100101000 : Fin 3 → ℚ := ![(2104119/8388608:ℚ), (348743/1048576:ℚ), (-398543/524288:ℚ)]

private def mixed_0100101000 : ℚ := (-16535/65536:ℚ)

private def form_0100101000 : CornerBilinear := cornerBilinearOf 0 shift_0100101000 mixed_0100101000

private theorem check_0100101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101000) (cross:=mixed_0100101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101000) (ps:=profiles) box_0100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt44 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw140,pw18,pw95] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0100101001 : RayRectangle := box_010010100.half true true

private def box_01001010010 : RayRectangle := box_0100101001.half false false

private def box_010010100100 : RayRectangle := box_01001010010.half true false

private def pw298 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (11232047/33554432:ℚ) (1764743620154,1764743620177) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (29057839/33554432:ℚ) (7960880711675,7960880711690) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (32808145/33554432:ℚ) (9649787374492,9649787374497) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (5989167/33554432:ℚ) (651388768589,651388768604) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw298,pw211,![pw299,pw300,pw301,pw302]⟩

private def pw303 := cornerPower qLo qHi (12051757/33554432:ℚ) (1973185559440,1973185559465) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (28828973/33554432:ℚ) (7861730107971,7861730107986) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (33037011/33554432:ℚ) (9756697953982,9756697953986) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (6808877/33554432:ℚ) (798246543120,798246543136) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw298,pw264,![pw303,pw304,pw305,pw306]⟩

private def pw307 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw307.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (11/32:ℚ) pw160.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010100100 : Fin 3 → ℚ := ![(1061923/4194304:ℚ), (172637/524288:ℚ), (-49827/65536:ℚ)]

private def mixed_010010100100 : ℚ := (-1911/8192:ℚ)

private def form_010010100100 : CornerBilinear := cornerBilinearOf 0 shift_010010100100 mixed_010010100100

private theorem check_010010100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010100100) (cross:=mixed_010010100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010100100) (ps:=profiles) box_010010100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt54 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw140,pw18,pw27] (by decide +kernel) (gx:=gap42Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_010010100101 : RayRectangle := box_01001010010.half true true

private def box_0100101001010 : RayRectangle := box_010010100101.half false false

private def box_01001010010100 : RayRectangle := box_0100101001010.half true false

private def pw308 := cornerPower qLo qHi (23/64:ℚ) (1974967839573,1974967839597) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (6034001/16777216:ℚ) (1977402790753,1977402790778) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (14684753/16777216:ℚ) (8096638855526,8096638855541) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (16772527/16777216:ℚ) (9995570610983,9995570610986) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (3936849/16777216:ℚ) (1004970593559,1004970593578) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw111,pw308,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (11854575/33554432:ℚ) (1922262343699,1922262343723) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (29156079/33554432:ℚ) (8003581331661,8003581331676) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (33234193/33554432:ℚ) (9849156109600,9849156109604) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (7135983/33554432:ℚ) (859876175444,859876175461) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw313,pw264,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (6132717/16777216:ℚ) (2028921477785,2028921477810) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (14521325/16777216:ℚ) (7954286246638,7954286246654) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (16673811/16777216:ℚ) (9902488382164,9902488382168) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (3773421/16777216:ℚ) (939655487372,939655487390) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw313,pw308,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-55/64:ℚ) pw322.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (23/64:ℚ) pw134.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((23/64:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001010010100 : Fin 3 → ℚ := ![(1066961/4194304:ℚ), (85895/262144:ℚ), (-99685/131072:ℚ)]

private def mixed_01001010010100 : ℚ := (-921/4096:ℚ)

private def form_01001010010100 : CornerBilinear := cornerBilinearOf 0 shift_01001010010100 mixed_01001010010100

private theorem check_01001010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001010010100) (cross:=mixed_01001010010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001010010100) (ps:=profiles) box_01001010010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw140,pw18,pw27] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_01001010010101 : RayRectangle := box_0100101001010.half true true

private def box_010010100101010 : RayRectangle := box_01001010010101.half false false

private theorem check_010010100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100101010 :=
  adaptiveCornerCheck_omitted (r:=box_010010100101010) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8035355775031,8035355775046),
    (9248618931175,9248618931191),
    (9200224629603,9200224629620)⟩,⟨(2043448135087,2043448135112),
    (5495562684031,5495562684094),
    (5634096291049,5634096291111)⟩,⟨(1029700211990,1029700212009),
    (4195745877285,4195745877355),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010010100101011 : RayRectangle := box_01001010010101.half false true

private def box_0100101001010110 : RayRectangle := box_010010100101011.half true false

private def pw323 := cornerPower qLo qHi (111/128:ℚ) (7978319795984,7978319795999) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (12166635/33554432:ℚ) (2003079346598,2003079346622) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (29205995/33554432:ℚ) (8025309913032,8025309913047) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (33446421/33554432:ℚ) (9949028451503,9949028451506) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (7710187/33554432:ℚ) (972093986645,972093986663) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw323,pw308,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (47/128:ℚ) (2043448135087,2043448135112) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (6186153/16777216:ℚ) (2057012613546,2057012613571) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (14574761/16777216:ℚ) (8000728666153,8000728666168) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (16751447/16777216:ℚ) (9975666673998,9975666674001) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (3957929/16777216:ℚ) (1013512863862,1013512863881) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw323,pw328,![pw329,pw330,pw331,pw332]⟩

private def pw333 := cornerPower qLo qHi (6235665/16777216:ℚ) (2083167937444,2083167937469) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (14493201/16777216:ℚ) (7929883151949,7929883151965) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (16701935/16777216:ℚ) (9928974584779,9928974584783) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (3876369/16777216:ℚ) (980610699873,980610699891) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw313,pw328,![pw333,pw334,pw335,pw336]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (-111/128:ℚ) (-55/64:ℚ) pw322.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-111/128:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw337 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (23/64:ℚ) (47/128:ℚ) pw337.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((23/64:ℚ):ℝ) ((47/128:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw337 (B:=(23/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100101001010110 : Fin 3 → ℚ := ![(531701/2097152:ℚ), (42623/131072:ℚ), (-49787/65536:ℚ)]

private def mixed_0100101001010110 : ℚ := (-225/1024:ℚ)

private def form_0100101001010110 : CornerBilinear := cornerBilinearOf 0 shift_0100101001010110 mixed_0100101001010110

private theorem check_0100101001010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101001010110) (cross:=mixed_0100101001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101001010110) (ps:=profiles) box_0100101001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt66 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw120,pw18,pw27] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_0100101001010111 : RayRectangle := box_010010100101011.half true true

private theorem check_0100101001010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101001010111 :=
  adaptiveCornerCheck_omitted (r:=box_0100101001010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7921433907345,7921433907360),
    (9200224629603,9200224629620),
    (9151649036351,9151649036368)⟩,⟨(2078010383913,2078010383938),
    (5565135346622,5565135346685),
    (5634096291049,5634096291111)⟩,⟨(1003074095170,1003074095188),
    (4195745877285,4195745877355),
    (4362664867607,4362664867675)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100101011 :=
  adaptiveCornerCheck_split box_010010100101011 true check_0100101001010110 check_0100101001010111

private theorem check_01001010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010010101 :=
  adaptiveCornerCheck_split box_01001010010101 false check_010010100101010 check_010010100101011

private theorem check_0100101001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101001010 :=
  adaptiveCornerCheck_split box_0100101001010 true check_01001010010100 check_01001010010101

private def box_0100101001011 : RayRectangle := box_010010100101.half false true

private def pw338 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (6338765/16777216:ℚ) (2138022093449,2138022093474) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (14465229/16777216:ℚ) (7905639407720,7905639407736) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (16729907/16777216:ℚ) (9955343529798,9955343529801) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3979469/16777216:ℚ) (1022269074047,1022269074066) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw313,pw338,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower qLo qHi (12876511/33554432:ℚ) (2191453055292,2191453055317) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (28605151/33554432:ℚ) (7765208986939,7765208986956) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (33260833/33554432:ℚ) (9861672205782,9861672205786) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (7633631/33554432:ℚ) (956840232055,956840232073) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw298,pw338,![pw343,pw344,pw345,pw346]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw307.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (11/32:ℚ) (3/8:ℚ) pw134.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw347 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0100101001011 : Fin 3 → ℚ := ![(4218531/16777216:ℚ), (84751/262144:ℚ), (-99403/131072:ℚ)]

private def mixed_0100101001011 : ℚ := (-1799/8192:ℚ)

private def form_0100101001011 : CornerBilinear := cornerBilinearOf 0 shift_0100101001011 mixed_0100101001011

private theorem check_0100101001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101001011) (cross:=mixed_0100101001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101001011) (ps:=profiles) box_0100101001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt68 pt61 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw347,pw120,pw18,pw27] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_010010100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100101 :=
  adaptiveCornerCheck_split box_010010100101 false check_0100101001010 check_0100101001011

private theorem check_01001010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010010 :=
  adaptiveCornerCheck_split box_01001010010 true check_010010100100 check_010010100101

private def box_01001010011 : RayRectangle := box_0100101001.half false true

private def pw348 := cornerPower qLo qHi (13276423/33554432:ℚ) (2300302942680,2300302942706) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (27956487/33554432:ℚ) (7487973709583,7487973709600) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (32860921/33554432:ℚ) (9674402143800,9674402143805) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (6984967/33554432:ℚ) (831213310781,831213310798) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw288,pw338,![pw348,pw349,pw350,pw351]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw297.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw160.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw160 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01001010011 : Fin 3 → ℚ := ![(4148415/16777216:ℚ), (84013/262144:ℚ), (-792313/1048576:ℚ)]

private def mixed_01001010011 : ℚ := (-7275/32768:ℚ)

private def form_01001010011 : CornerBilinear := cornerBilinearOf 0 shift_01001010011 mixed_01001010011

private theorem check_01001010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001010011) (cross:=mixed_01001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001010011) (ps:=profiles) box_01001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt69 pt59 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw347,pw120,pw18,pw27] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private theorem check_0100101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101001 :=
  adaptiveCornerCheck_split box_0100101001 false check_01001010010 check_01001010011

private theorem check_010010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010100 :=
  adaptiveCornerCheck_split box_010010100 true check_0100101000 check_0100101001

private def box_010010101 : RayRectangle := box_01001010.half false true

private def pw352 := cornerPower qLo qHi (14084027/33554432:ℚ) (2525995750037,2525995750063) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (26666939/33554432:ℚ) (6947965188513,6947965188533) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (32053317/33554432:ℚ) (9300276026158,9300276026165) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (5695419/33554432:ℚ) (601483207534,601483207548) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw43,pw338,![pw352,pw353,pw354,pw355]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw27.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010101 : Fin 3 → ℚ := ![(125377/524288:ℚ), (330417/1048576:ℚ), (-1572889/2097152:ℚ)]

private def mixed_010010101 : ℚ := (-29815/131072:ℚ)

private def form_010010101 : CornerBilinear := cornerBilinearOf 0 shift_010010101 mixed_010010101

private theorem check_010010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010101) (cross:=mixed_010010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010101) (ps:=profiles) box_010010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt70 pt26 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw120,pw18,pw95] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_01001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001010 :=
  adaptiveCornerCheck_split box_01001010 false check_010010100 check_010010101

private def box_01001011 : RayRectangle := box_0100101.half true true

private def box_010010110 : RayRectangle := box_01001011.half false false

private def box_0100101100 : RayRectangle := box_010010110.half true false

private def box_01001011000 : RayRectangle := box_0100101100.half false false

private def box_010010110000 : RayRectangle := box_01001011000.half true false

private def box_0100101100000 : RayRectangle := box_010010110000.half false false

private theorem check_0100101100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100000 :=
  adaptiveCornerCheck_omitted (r:=box_0100101100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(2254005459782,2254005459808),
    (5634096291049,5634096291111),
    (5904169184603,5904169184663)⟩,⟨(1166645387911,1166645387931),
    (4279782806063,4279782806133),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100101100001 : RayRectangle := box_010010110000.half false true

private def box_01001011000010 : RayRectangle := box_0100101100001.half true false

private def box_010010110000100 : RayRectangle := box_01001011000010.half false false

private def box_0100101100001000 : RayRectangle := box_010010110000100.half true false

private theorem check_0100101100001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100001000 :=
  adaptiveCornerCheck_omitted (r:=box_0100101100001000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7808113529097,7808113529113),
    (9151649036351,9151649036368),
    (9102889814816,9102889814834)⟩,⟨(2147774384999,2147774385024),
    (5634096291049,5634096291111),
    (5702463475604,5702463475665)⟩,⟨(1003074095170,1003074095188),
    (4195745877285,4195745877355),
    (4362664867607,4362664867675)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100101100001001 : RayRectangle := box_010010110000100.half true true

private theorem check_0100101100001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100001001 :=
  adaptiveCornerCheck_omitted (r:=box_0100101100001001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7808113529097,7808113529113),
    (9151649036351,9151649036368),
    (9102889814816,9102889814834)⟩,⟨(2218384952891,2218384952916),
    (5702463475604,5702463475665),
    (5770253977045,5770253977105)⟩,⟨(1056582897622,1056582897641),
    (4279782806063,4279782806133),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110000100 :=
  adaptiveCornerCheck_split box_010010110000100 true check_0100101100001000 check_0100101100001001

private def box_010010110000101 : RayRectangle := box_01001011000010.half false true

private def pw356 := cornerPower qLo qHi (109/128:ℚ) (7751679607929,7751679607945) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (12776939/33554432:ℚ) (2164654846068,2164654846094) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (28767723/33554432:ℚ) (7835272900229,7835272900245) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (33360405/33554432:ℚ) (9908505381143,9908505381147) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (7796203/33554432:ℚ) (989338628872,989338628891) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw356,pw338,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (25/64:ℚ) (2254005459782,2254005459808) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (13190661/33554432:ℚ) (2276796018843,2276796018869) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (28657157/33554432:ℚ) (7787596825347,7787596825363) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (33470971/33554432:ℚ) (9960605416639,9960605416642) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (8209925/33554432:ℚ) (1073833541130,1073833541149) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw356,pw361,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (13290665/33554432:ℚ) (2304215224636,2304215224662) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (28495017/33554432:ℚ) (7717876457418,7717876457434) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (33370967/33554432:ℚ) (9913477965989,9913477965992) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (8047785/33554432:ℚ) (1040415259966,1040415259985) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw298,pw361,![pw366,pw367,pw368,pw369]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (-109/128:ℚ) (-27/32:ℚ) pw307.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-109/128:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw307 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (25/64:ℚ) pw273.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((25/64:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw273 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010110000101 : Fin 3 → ℚ := ![(4206369/16777216:ℚ), (10467/32768:ℚ), (-99333/131072:ℚ)]

private def mixed_010010110000101 : ℚ := (-27/128:ℚ)

private def form_010010110000101 : CornerBilinear := cornerBilinearOf 0 shift_010010110000101 mixed_010010110000101

private theorem check_010010110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010110000101) (cross:=mixed_010010110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010110000101) (ps:=profiles) box_010010110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt69 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw347,pw120,pw18,pw27] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_01001011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011000010 :=
  adaptiveCornerCheck_split box_01001011000010 false check_010010110000100 check_010010110000101

private def box_01001011000011 : RayRectangle := box_0100101100001.half true true

private theorem check_01001011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011000011 :=
  adaptiveCornerCheck_omitted (r:=box_01001011000011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7751679607929,7751679607945),
    (9151649036351,9151649036368),
    (9053944576526,9053944576545)⟩,⟨(2325872551396,2325872551422),
    (5770253977045,5770253977105),
    (5904169184603,5904169184663)⟩,⟨(1111111111109,1111111111128),
    (4279782806063,4279782806133),
    (4604886430369,4604886430437)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0100101100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100001 :=
  adaptiveCornerCheck_split box_0100101100001 true check_01001011000010 check_01001011000011

private theorem check_010010110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110000 :=
  adaptiveCornerCheck_split box_010010110000 false check_0100101100000 check_0100101100001

private def box_010010110001 : RayRectangle := box_01001011000.half true true

private theorem check_010010110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110001 :=
  adaptiveCornerCheck_omitted (r:=box_010010110001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01001011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011000 :=
  adaptiveCornerCheck_split box_01001011000 true check_010010110000 check_010010110001

private def box_01001011001 : RayRectangle := box_0100101100.half false true

private def box_010010110010 : RayRectangle := box_01001011001.half true false

private def pw370 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (6852973/16777216:ℚ) (2419367231024,2419367231050) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (14193005/16777216:ℚ) (7671133538625,7671133538642) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (16739987/16777216:ℚ) (9964852177735,9964852177738) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (4231533/16777216:ℚ) (1126783044520,1126783044540) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw298,pw370,![pw371,pw372,pw373,pw374]⟩

private def pw375 := cornerPower qLo qHi (7054615/16777216:ℚ) (2533163852195,2533163852222) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (13870359/16777216:ℚ) (7396581910533,7396581910551) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (16538345/16777216:ℚ) (9775277467180,9775277467184) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (3908887/16777216:ℚ) (993680753419,993680753438) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw288,pw370,![pw375,pw376,pw377,pw378]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (13/32:ℚ) pw273.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw273 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010110010 : Fin 3 → ℚ := ![(4148829/16777216:ℚ), (20605/65536:ℚ), (-396191/524288:ℚ)]

private def mixed_010010110010 : ℚ := (-843/4096:ℚ)

private def form_010010110010 : CornerBilinear := cornerBilinearOf 0 shift_010010110010 mixed_010010110010

private theorem check_010010110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010110010) (cross:=mixed_010010110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010110010) (ps:=profiles) box_010010110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt75 pt70 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw139,pw120,pw18,pw129] (by decide +kernel) (gx:=gap50Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_010010110011 : RayRectangle := box_01001011001.half true true

private def box_0100101100110 : RayRectangle := box_010010110011.half false false

private theorem check_0100101100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100110 :=
  adaptiveCornerCheck_omitted (r:=box_0100101100110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(2546421912146,2546421912172),
    (5904169184603,5904169184663),
    (6165745954114,6165745954171)⟩,⟨(1166645387911,1166645387931),
    (4279782806063,4279782806133),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0100101100111 : RayRectangle := box_010010110011.half false true

private def pw379 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (1738409/4194304:ℚ) (2475935086720,2475935086747) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (3507881/4194304:ℚ) (7533261657079,7533261657096) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (4159831/4194304:ℚ) (9870045383024,9870045383028) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (1017513/4194304:ℚ) (1059395112004,1059395112023) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw379,pw370,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3685671/8388608:ℚ) (2715774199510,2715774199537) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (6962471/8388608:ℚ) (7442768837523,7442768837541) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (8372953/8388608:ℚ) (9970437239554,9970437239558) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (2243879/8388608:ℚ) (1236821672354,1236821672375) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw379,pw384,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (7473123/16777216:ℚ) (2775447469883,2775447469910) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (13764579/16777216:ℚ) (7307375699302,7307375699320) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (16644125/16777216:ℚ) (9874559479286,9874559479290) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (4327395/16777216:ℚ) (1167508624017,1167508624037) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw288,pw384,![pw389,pw390,pw391,pw392]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (-53/64:ℚ) (-13/16:ℚ) pw297.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-53/64:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (13/32:ℚ) (7/16:ℚ) pw347.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((13/32:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw347 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw393 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_0100101100111 : Fin 3 → ℚ := ![(2065841/8388608:ℚ), (40519/131072:ℚ), (-49517/65536:ℚ)]

private def mixed_0100101100111 : ℚ := (-401/2048:ℚ)

private def form_0100101100111 : CornerBilinear := cornerBilinearOf 0 shift_0100101100111 mixed_0100101100111

private theorem check_0100101100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101100111) (cross:=mixed_0100101100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101100111) (ps:=profiles) box_0100101100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw393,pw307,pw18,pw129] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private theorem check_010010110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110011 :=
  adaptiveCornerCheck_split box_010010110011 false check_0100101100110 check_0100101100111

private theorem check_01001011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011001 :=
  adaptiveCornerCheck_split box_01001011001 true check_010010110010 check_010010110011

private theorem check_0100101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101100 :=
  adaptiveCornerCheck_split box_0100101100 false check_01001011000 check_01001011001

private def box_0100101101 : RayRectangle := box_010010110.half true true

private theorem check_0100101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101101 :=
  adaptiveCornerCheck_omitted (r:=box_0100101101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010110 :=
  adaptiveCornerCheck_split box_010010110 true check_0100101100 check_0100101101

private def box_010010111 : RayRectangle := box_01001011.half false true

private def box_0100101110 : RayRectangle := box_010010111.half true false

private def pw394 := cornerPower qLo qHi (15766691/33554432:ℚ) (3020768915480,3020768915507) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (26252451/33554432:ℚ) (6777579821810,6777579821831) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (32467805/33554432:ℚ) (9491609237443,9491609237449) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (7378083/33554432:ℚ) (906570524131,906570524148) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw43,pw384,![pw394,pw395,pw396,pw397]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw273.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw273 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0100101110 : Fin 3 → ℚ := ![(4022477/16777216:ℚ), (159009/524288:ℚ), (-197045/262144:ℚ)]

private def mixed_0100101110 : ℚ := (-12841/65536:ℚ)

private def form_0100101110 : CornerBilinear := cornerBilinearOf 0 shift_0100101110 mixed_0100101110

private theorem check_0100101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100101110) (cross:=mixed_0100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100101110) (ps:=profiles) box_0100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt79 pt71 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw307,pw18,pw129] (by decide +kernel) (gx:=gap52Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_0100101111 : RayRectangle := box_010010111.half true true

private def box_01001011110 : RayRectangle := box_0100101111.half false false

private def box_010010111100 : RayRectangle := box_01001011110.half true false

private def pw398 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (15787203/33554432:ℚ) (3027000078863,3027000078890) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (27321539/33554432:ℚ) (7220220248817,7220220248836) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (33495869/33554432:ℚ) (9972351561354,9972351561357) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (9495747/33554432:ℚ) (1352354836731,1352354836752) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw288,pw398,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (3838807/8388608:ℚ) (2896778840783,2896778840810) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (6722391/8388608:ℚ) (7040123670450,7040123670470) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (8219817/8388608:ℚ) (9682964619772,9682964619777) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (2003799/8388608:ℚ) (1033745573660,1033745573679) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw403,pw384,![pw404,pw405,pw406,pw407]⟩

private def pw408 := cornerPower qLo qHi (8099611/16777216:ℚ) (3153163715231,3153163715258) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (13342491/16777216:ℚ) (6955417622451,6955417622471) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (16541925/16777216:ℚ) (9778631494215,9778631494219) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (4429595/16777216:ℚ) (1211511734566,1211511734586) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw403,pw398,![pw408,pw409,pw410,pw411]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw37.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw139.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010010111100 : Fin 3 → ℚ := ![(254769/1048576:ℚ), (1233/4096:ℚ), (-395631/524288:ℚ)]

private def mixed_010010111100 : ℚ := (-3037/16384:ℚ)

private def form_010010111100 : CornerBilinear := cornerBilinearOf 0 shift_010010111100 mixed_010010111100

private theorem check_010010111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010010111100) (cross:=mixed_010010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010010111100) (ps:=profiles) box_010010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw307,pw18,pw160] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_010010111101 : RayRectangle := box_01001011110.half true true

private theorem check_010010111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010111101 :=
  adaptiveCornerCheck_omitted (r:=box_010010111101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(1339159542896,1339159542917),
    (4444444444440,4444444444509),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01001011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011110 :=
  adaptiveCornerCheck_split box_01001011110 true check_010010111100 check_010010111101

private def box_01001011111 : RayRectangle := box_0100101111.half false true

private def pw412 := cornerPower qLo qHi (17046801/33554432:ℚ) (3418624757097,3418624757125) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (26483985/33554432:ℚ) (6872565041383,6872565041403) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (33284847/33554432:ℚ) (9872959572352,9872959572356) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (9706769/33554432:ℚ) (1400296529642,1400296529664) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw403,pw3,![pw412,pw413,pw414,pw415]⟩

private def pw416 := cornerPower qLo qHi (2183017/4194304:ℚ) (3552222965599,3552222965626) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (3231593/4194304:ℚ) (6614754064463,6614754064485) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (4108439/4194304:ℚ) (9677477816967,9677477816972) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (1134441/4194304:ℚ) (1258736077358,1258736077378) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw43,pw3,![pw416,pw417,pw418,pw419]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw17.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw139.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw139 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw420 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_01001011111 : Fin 3 → ℚ := ![(500503/2097152:ℚ), (153929/524288:ℚ), (-789797/1048576:ℚ)]

private def mixed_01001011111 : ℚ := (-367/2048:ℚ)

private def form_01001011111 : CornerBilinear := cornerBilinearOf 0 shift_01001011111 mixed_01001011111

private theorem check_01001011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001011111) (cross:=mixed_01001011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001011111) (ps:=profiles) box_01001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt80 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw420,pw297,pw18,pw160] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_0100101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101111 :=
  adaptiveCornerCheck_split box_0100101111 false check_01001011110 check_01001011111

private theorem check_010010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010111 :=
  adaptiveCornerCheck_split box_010010111 true check_0100101110 check_0100101111

private theorem check_01001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001011 :=
  adaptiveCornerCheck_split box_01001011 false check_010010110 check_010010111

private theorem check_0100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100101 :=
  adaptiveCornerCheck_split box_0100101 true check_01001010 check_01001011

private theorem check_010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010010 :=
  adaptiveCornerCheck_split box_010010 false check_0100100 check_0100101

private def box_010011 : RayRectangle := box_01001.half false true

private def pw421 := cornerPower qLo qHi (10445555/16777216:ℚ) (4718817064672,4718817064699) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (14720269/16777216:ℚ) (8127697905179,8127697905194) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (2056947/16777216:ℚ) (359179681942,359179681953) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw421,pw421,pw422,pw423]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw27.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw424 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_010011 : Fin 3 → ℚ := ![(1474603/8388608:ℚ), (472383/2097152:ℚ), (-691055/1048576:ℚ)]

private def mixed_010011 : ℚ := (-44359/524288:ℚ)

private def form_010011 : CornerBilinear := cornerBilinearOf 0 shift_010011 mixed_010011

private theorem check_010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010011) (cross:=mixed_010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010011) (ps:=profiles) box_010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt85 pt27 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw424,pw307,pw18,pw129] (by decide +kernel) (gx:=gap17Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_01001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_split box_01001 false check_010010 check_010011

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def box_01010 : RayRectangle := box_0101.half false false

private def box_010100 : RayRectangle := box_01010.half true false

private def box_0101000 : RayRectangle := box_010100.half false false

private def box_01010000 : RayRectangle := box_0101000.half true false

private def box_010100000 : RayRectangle := box_01010000.half false false

private theorem check_010100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100000 :=
  adaptiveCornerCheck_omitted (r:=box_010100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3669518874201,3669518874229),
    (6165745954114,6165745954171),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010100001 : RayRectangle := box_01010000.half false true

private theorem check_010100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100001 :=
  adaptiveCornerCheck_omitted (r:=box_010100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(3009222285514,3009222285541),
    (5634096291049,5634096291111),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010000 :=
  adaptiveCornerCheck_split box_01010000 false check_010100000 check_010100001

private def box_01010001 : RayRectangle := box_0101000.half true true

private def box_010100010 : RayRectangle := box_01010001.half false false

private def pw425 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (20009769/33554432:ℚ) (4407207816221,4407207816249) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (32592681/33554432:ℚ) (9549535153071,9549535153077) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (34516183/33554432:ℚ) (10458081952812,10458081952818) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw425,![pw426,pw427,pw428,pw426]⟩

private def pw429 := cornerPower qLo qHi (5859657/8388608:ℚ) (5662846376947,5662846376971) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (7956809/8388608:ℚ) (9196521229310,9196521229318) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (8820407/8388608:ℚ) (10828047734257,10828047734266) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw43,![pw429,pw430,pw431,pw429]⟩

private def pw432 := cornerPower qLo qHi (10386309/16777216:ℚ) (4676466615460,4676466615486) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (15629189/16777216:ℚ) (8937362668531,8937362668540) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (16876667/16777216:ℚ) (10094115237464,10094115237468) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (9337733/16777216:ℚ) (3950583164505,3950583164532) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw70,pw425,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower qLo qHi (12109255/16777216:ℚ) (5964381208117,5964381208141) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (15254983/16777216:ℚ) (8600587188166,8600587188178) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (17250873/16777216:ℚ) (10451149736754,10451149736761) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (11060679/16777216:ℚ) (5166778988873,5166778988899) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw70,pw43,![pw436,pw437,pw438,pw439]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw424.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw424 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw440 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_010100010 : Fin 3 → ℚ := ![(1534399/8388608:ℚ), (92723/262144:ℚ), (-1604235/2097152:ℚ)]

private def mixed_010100010 : ℚ := (-17033/131072:ℚ)

private def form_010100010 : CornerBilinear := cornerBilinearOf 0 shift_010100010 mixed_010100010

private theorem check_010100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100010) (cross:=mixed_010100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100010) (ps:=profiles) box_010100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw55,pw440] (by decide +kernel) (gx:=gap6Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_010100011 : RayRectangle := box_01010001.half false true

private theorem check_010100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100011 :=
  adaptiveCornerCheck_omitted (r:=box_010100011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(4376936354876,4376936354903),
    (6666666666663,6666666666715),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010001 :=
  adaptiveCornerCheck_split box_01010001 false check_010100010 check_010100011

private theorem check_0101000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101000 :=
  adaptiveCornerCheck_split box_0101000 true check_01010000 check_01010001

private def box_0101001 : RayRectangle := box_010100.half false true

private def box_01010010 : RayRectangle := box_0101001.half true false

private def box_010100100 : RayRectangle := box_01010010.half false false

private theorem check_010100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100100 :=
  adaptiveCornerCheck_omitted (r:=box_010100100) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(2398568731244,2398568731270),
    (5064145854069,5064145854135),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_010100101 : RayRectangle := box_01010010.half false true

private theorem check_010100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100101 :=
  adaptiveCornerCheck_omitted (r:=box_010100101) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (6666666666663,6666666666715),
    (7596218781107,7596218781148)⟩,⟨(1840611287094,1840611287117),
    (4444444444440,4444444444509),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010010 :=
  adaptiveCornerCheck_split box_01010010 false check_010100100 check_010100101

private def box_01010011 : RayRectangle := box_0101001.half true true

private theorem check_01010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010011 :=
  adaptiveCornerCheck_omitted (r:=box_01010011) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(3333333333331,3333333333358),
    (5634096291049,5634096291111),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101001 :=
  adaptiveCornerCheck_split box_0101001 true check_01010010 check_01010011

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_split box_010100 false check_0101000 check_0101001

private def box_010101 : RayRectangle := box_01010.half true true

private def box_0101010 : RayRectangle := box_010101.half false false

private def box_01010100 : RayRectangle := box_0101010.half true false

private def pw441 := cornerPower qLo qHi (26904817/33554432:ℚ) (7046454240682,7046454240702) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (31099121/33554432:ℚ) (8865299664816,8865299664826) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (36009743/33554432:ℚ) (11184356618951,11184356618962) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw111,![pw441,pw442,pw443,pw441]⟩

private def pw444 := cornerPower qLo qHi (25005653/33554432:ℚ) (6274538064459,6274538064482) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (29199957/33554432:ℚ) (8022680398084,8022680398098) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33714603/33554432:ℚ) (10075763234091,10075763234095) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (20811349/33554432:ℚ) (4690294031081,4690294031108) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw111,pw43,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (445353/524288:ℚ) (7721128560443,7721128560459) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (537687/524288:ℚ) (10408079115210,10408079115216) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (379817/524288:ℚ) (5999462636572,5999462636595) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw111,pw111,![pw448,pw448,pw449,pw450]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw120.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap67Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw17.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw451 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_01010100 : Fin 3 → ℚ := ![(1537761/8388608:ℚ), (714627/2097152:ℚ), (-1615037/2097152:ℚ)]

private def mixed_01010100 : ℚ := (-15375/131072:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 0 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw29,pw451,pw297] (by decide +kernel) (gx:=gap66Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half true true

private def pw452 := cornerPower qLo qHi (7600691/8388608:ℚ) (8552739441007,8552739441019) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (9176525/8388608:ℚ) (11529091226033,11529091226047) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw452,pw452,pw453,pw452]⟩

private def pw454 := cornerPower qLo qHi (32125317/33554432:ℚ) (9333408929364,9333408929371) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (27931013/33554432:ℚ) (7477162306088,7477162306105) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (34983547/33554432:ℚ) (10683410844916,10683410844923) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw111,pw0,![pw454,pw455,pw456,pw455]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw120.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw120 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw457 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_01010101 : Fin 3 → ℚ := ![(2140849/4194304:ℚ), (1372823/2097152:ℚ), (-2399019/2097152:ℚ)]

private def mixed_01010101 : ℚ := (-62389/131072:ℚ)

private def form_01010101 : CornerBilinear := cornerBilinearOf 0 shift_01010101 mixed_01010101

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101) (cross:=mixed_01010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101) (ps:=profiles) box_01010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt94 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw79,pw457,pw140] (by decide +kernel) (gx:=gap66Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 true check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half false true

private def box_01010110 : RayRectangle := box_0101011.half true false

private theorem check_01010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010110 :=
  adaptiveCornerCheck_omitted (r:=box_01010110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_01010111 : RayRectangle := box_0101011.half true true

private theorem check_01010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010111 :=
  adaptiveCornerCheck_omitted (r:=box_01010111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_split box_0101011 true check_01010110 check_01010111

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 false check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 true check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half false true

private def box_010110 : RayRectangle := box_01011.half true false

private def box_0101100 : RayRectangle := box_010110.half false false

private def box_01011000 : RayRectangle := box_0101100.half true false

private def box_010110000 : RayRectangle := box_01011000.half false false

private def box_0101100000 : RayRectangle := box_010110000.half true false

private theorem check_0101100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100000 :=
  adaptiveCornerCheck_omitted (r:=box_0101100000) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(1111111111109,1111111111128),
    (3756064194031,3756064194101),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101100001 : RayRectangle := box_010110000.half true true

private theorem check_0101100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100001 :=
  adaptiveCornerCheck_omitted (r:=box_0101100001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110000 :=
  adaptiveCornerCheck_split box_010110000 true check_0101100000 check_0101100001

private def box_010110001 : RayRectangle := box_01011000.half false true

private def pw458 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (17877/32768:ℚ) (3827442948367,3827442948395) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (24021/32768:ℚ) (6112991291694,6112991291717) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (31275/32768:ℚ) (9287532834726,9287532834734) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (7637/32768:ℚ) (994187264412,994187264430) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw458,pw3,![pw459,pw460,pw461,pw462]⟩

private def pw463 := cornerPower qLo qHi (10879937/16777216:ℚ) (5033601513902,5033601513929) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (11928513/16777216:ℚ) (5823898780791,5823898780815) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (16383039/16777216:ℚ) (9630183872031,9630183872036) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (5637057/16777216:ℚ) (1775230794064,1775230794088) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw458,pw425,![pw463,pw464,pw465,pw466]⟩

private def pw467 := cornerPower qLo qHi (19157727/33554432:ℚ) (4113492956500,4113492956527) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (23352031/33554432:ℚ) (5629721472403,5629721472428) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (31173921/33554432:ℚ) (8899119477969,8899119477979) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (6574815/33554432:ℚ) (755193725365,755193725382) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw425,pw3,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower qLo qHi (5658009/8388608:ℚ) (5357100343908,5357100343934) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (7973479/8388608:ℚ) (9227077841216,9227077841224) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (2512281/8388608:ℚ) (1479378362769,1479378362791) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw425,pw425,![pw471,pw471,pw472,pw473]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw424.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw424 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw474 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_010110001 : Fin 3 → ℚ := ![(3819255/16777216:ℚ), (278829/1048576:ℚ), (-1581987/2097152:ℚ)]

private def mixed_010110001 : ℚ := (-20483/131072:ℚ)

private def form_010110001 : CornerBilinear := cornerBilinearOf 0 shift_010110001 mixed_010110001

private theorem check_010110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010110001) (cross:=mixed_010110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010110001) (ps:=profiles) box_010110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw474,pw17,pw18,pw134] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel) hx hy)

private theorem check_01011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011000 :=
  adaptiveCornerCheck_split box_01011000 false check_010110000 check_010110001

private def box_01011001 : RayRectangle := box_0101100.half true true

private theorem check_01011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011001 :=
  adaptiveCornerCheck_omitted (r:=box_01011001) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101100 :=
  adaptiveCornerCheck_split box_0101100 true check_01011000 check_01011001

private def box_0101101 : RayRectangle := box_010110.half false true

private def pw475 := cornerPower qLo qHi (26144995/33554432:ℚ) (6733662695802,6733662695823) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (21950691/33554432:ℚ) (5103742139086,5103742139112) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (32575261/33554432:ℚ) (9541446776046,9541446776052) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (13562083/33554432:ℚ) (2379241440808,2379241440834) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw425,pw43,![pw475,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (6988711/8388608:ℚ) (7487276231117,7487276231135) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (4891559/8388608:ℚ) (4253380703319,4253380703346) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (7691353/8388608:ℚ) (8714997575897,8714997575908) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (2794407/8388608:ℚ) (1751211184108,1751211184132) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw3,pw43,![pw479,pw480,pw481,pw482]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101101 : Fin 3 → ℚ := ![(1845885/8388608:ℚ), (516701/2097152:ℚ), (-1587647/2097152:ℚ)]

private def mixed_0101101 : ℚ := (-38233/262144:ℚ)

private def form_0101101 : CornerBilinear := cornerBilinearOf 0 shift_0101101 mixed_0101101

private theorem check_0101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101101) (cross:=mixed_0101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101101) (ps:=profiles) box_0101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt100 pt86 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw307,pw440,pw18,pw347] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private theorem check_010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010110 :=
  adaptiveCornerCheck_split box_010110 false check_0101100 check_0101101

private def box_010111 : RayRectangle := box_01011.half true true

private def box_0101110 : RayRectangle := box_010111.half false false

private theorem check_0101110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101110 :=
  adaptiveCornerCheck_omitted (r:=box_0101110) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (5634096291049,5634096291111),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0101111 : RayRectangle := box_010111.half false true

private theorem check_0101111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101111 :=
  adaptiveCornerCheck_omitted (r:=box_0101111) (main:=0) ![⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (4444444444440,4444444444509),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010111 :=
  adaptiveCornerCheck_split box_010111 false check_0101110 check_0101111

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_split box_01011 true check_010110 check_010111

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 false check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw483 := cornerPower qLo qHi (5407755/16777216:ℚ) (1662146733280,1662146733304) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (9602059/16777216:ℚ) (4129291857645,4129291857673) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (11369461/16777216:ℚ) (5397255846730,5397255846756) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (7175157/16777216:ℚ) (2602109571524,2602109571551) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw483,pw484,pw485,pw486]⟩

private def pw487 := cornerPower qLo qHi (24485987/33554432:ℚ) (6069123458694,6069123458718) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (16097379/33554432:ℚ) (3121801803779,3121801803806) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (25845661/33554432:ℚ) (6611881905415,6611881905437) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (679837/33554432:ℚ) (20706730192,20706730196) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw487,pw488,pw489,pw490]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw27.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw27 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap74Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap74 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100 : Fin 3 → ℚ := ![(2747165/16777216:ℚ), (979763/4194304:ℚ), (-5662205/8388608:ℚ)]

private def mixed_01100 : ℚ := (-23771/131072:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt86 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw17,pw140,pw139] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half false true

private def pw491 := cornerPower qLo qHi (14212049/16777216:ℚ) (7687454010989,7687454011006) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (5823441/16777216:ℚ) (1869157896595,1869157896619) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (10953775/16777216:ℚ) (5087853015556,5087853015583) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (2565167/16777216:ℚ) (509680297554,509680297567) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw491,pw492,pw493,pw494]⟩

private def gap75Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap75 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101 : Fin 3 → ℚ := ![(158731/1048576:ℚ), (386147/2097152:ℚ), (-2898985/4194304:ℚ)]

private def mixed_01101 : ℚ := (-516101/2097152:ℚ)

private def form_01101 : CornerBilinear := cornerBilinearOf 0 shift_01101 mixed_01101

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101) (cross:=mixed_01101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101) (ps:=profiles) box_01101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt103 pt7 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw30,pw37,pw30] (by decide +kernel) (gx:=gap75Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw495 := cornerPower qLo qHi (17569623/16777216:ℚ) (10758870622780,10758870622788) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (9181015/16777216:ℚ) (3846011141461,3846011141489) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (15984809/16777216:ℚ) (9261814174740,9261814174747) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw495,pw496,pw497,pw496]⟩

private def pw498 := cornerPower qLo qHi (19507781/16777216:ℚ) (12699773792699,12699773792722) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (6924869/16777216:ℚ) (2459720168757,2459720168783) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (14046651/16777216:ℚ) (7546137833109,7546137833126) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw498,pw499,pw500,pw499]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw501 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw502 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_01110 : Fin 3 → ℚ := ![(1753683/8388608:ℚ), (440433/2097152:ℚ), (-3211203/4194304:ℚ)]

private def mixed_01110 : ℚ := (-281439/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 0 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt105 pt103 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw501,pw424,pw29,pw502] (by decide +kernel) (gx:=gap73Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half false true

private def pw503 := cornerPower qLo qHi (43098141/33554432:ℚ) (14869594575775,14869594575817) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (9543709/33554432:ℚ) (1363197062818,1363197062839) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (24010723/33554432:ℚ) (5883478538922,5883478538946) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw503,pw504,pw505,pw504]⟩

private def shift_01111 : Fin 3 → ℚ := ![(3027161/16777216:ℚ), (400661/4194304:ℚ), (-6285435/8388608:ℚ)]

private def mixed_01111 : ℚ := (-36117/524288:ℚ)

private def form_01111 : CornerBilinear := cornerBilinearOf 0 shift_01111 mixed_01111

private theorem check_01111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01111) (cross:=mixed_01111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01111) (ps:=profiles) box_01111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt106 pt104 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw14,pw307,pw139] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel) hx hy)

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 false check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw506 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw506,pw506,pw506,pw507]⟩

private def pw508 := cornerPower qLo qHi (63526931/33554432:ℚ) (27501998785476,27501998785666) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (3581933/33554432:ℚ) (288402505129,288402505139) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw508,pw509,pw509,pw509]⟩

private def gap77Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap77 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap78Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap78 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw510 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw511 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(809867/33554432:ℚ), (2746061/33554432:ℚ), (-19897285/33554432:ℚ)]

private def mixed_1 : ℚ := (-10049209/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 0 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw510,pw440,pw440,pw511] (by decide +kernel) (gx:=gap77Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 6 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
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


end HlawkaExplicitHighZeroBox11000Ray0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(69/440:ℚ), (173/440:ℚ), (9/20:ℚ), (0:ℚ)], ![(621/4000:ℚ), (1557/4000:ℚ), (891/2000:ℚ), (1/100:ℚ)], ![(69/440:ℚ), (367/990:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(621/4000:ℚ), (367/1000:ℚ), (1871/4000:ℚ), (1/100:ℚ)], ![(133/990:ℚ), (173/440:ℚ), (1871/3960:ℚ), (0:ℚ)], ![(133/1000:ℚ), (1557/4000:ℚ), (1871/4000:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9/20:ℚ), (173/440:ℚ), (69/440:ℚ)], ![(2570128394551/5808000000000:ℚ), (50211045713647/127776000000000:ℚ), (21022129606231/127776000000000:ℚ)], ![(1871/3960:ℚ), (367/990:ℚ), (69/440:ℚ)], ![(531152530375451/1149984000000000:ℚ), (35760327525029/95832000000000:ℚ), (189707539324201/1149984000000000:ℚ)], ![(1871/3960:ℚ), (173/440:ℚ), (133/990:ℚ)], ![(532301084858579/1149984000000000:ℚ), (453556338774073/1149984000000000:ℚ), (13677214697279/95832000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox11000Ray0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

