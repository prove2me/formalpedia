-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:14:24.528161+00:00
-- url     : https://prove2.me/submissions/61b34371-66d0-4697-ba14-82673a8855ea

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

namespace HlawkaExplicitHighZeroBox10011011Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)]⟩,
  ⟨![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)]⟩,
  ⟨![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)],![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)]⟩,
  ⟨![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)]⟩,
  ⟨![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def box_00000000 : RayRectangle := box_0000000.half false false

private def box_000000000 : RayRectangle := box_00000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (14587435/16777216:ℚ) (8011758557255,8011758557270) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16684587/16777216:ℚ) (9912633757509,9912633757512) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16869845/16777216:ℚ) (10087648861793,10087648861797) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (14072349/16777216:ℚ) (7568030694233,7568030694250) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (16169501/16777216:ℚ) (9431998099998,9431998100005) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16336355/16777216:ℚ) (9586726354290,9586726354296) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (15120925/16777216:ℚ) (8481103382834,8481103382846) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_000000000 : Fin 3 → ℚ := ![(20497/1048576:ℚ), (2901499/16777216:ℚ), (-1698253/2097152:ℚ)]

private def mixed_000000000 : ℚ := (299/131072:ℚ)

private def form_000000000 : CornerBilinear := cornerBilinearOf 1 shift_000000000 mixed_000000000

private theorem check_000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000) (cross:=mixed_000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000) (ps:=profiles) box_000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw20,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_000000001 : RayRectangle := box_00000000.half true true

private def box_0000000010 : RayRectangle := box_000000001.half false false

private def box_00000000100 : RayRectangle := box_0000000010.half true false

private def box_000000001000 : RayRectangle := box_00000000100.half false false

private def box_0000000010000 : RayRectangle := box_000000001000.half false false

private theorem check_0000000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010000 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010000) (main:=1) ![⟨(9938158176039,9938158176042),
    (10000000000000,10000000000000),
    (9954225439315,9954225439319)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(7695396914094,7695396914110),
    (9296834227374,9296834227390),
    (8856253776909,8856253776931)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000000010001 : RayRectangle := box_000000001000.half false true

private def pw21 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (29046097/33554432:ℚ) (7955782621229,7955782621244) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (33240401/33554432:ℚ) (9852072249192,9852072249196) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (33606319/33554432:ℚ) (10024520199385,10024520199388) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (29308241/33554432:ℚ) (8069885736133,8069885736148) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw21,pw3,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (27153187/33554432:ℚ) (7149832272070,7149832272089) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (33444643/33554432:ℚ) (9948190198696,9948190198699) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (33402077/33554432:ℚ) (9928129889480,9928129889484) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (27415331/33554432:ℚ) (7259544974892,7259544974910) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw21,pw26,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (28917325/33554432:ℚ) (7899952096969,7899952096984) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (33111629/33554432:ℚ) (9791648295240,9791648295244) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (33472947/33554432:ℚ) (9961537448707,9961537448710) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (29441613/33554432:ℚ) (8128168290657,8128168290671) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw31,pw3,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower qLo qHi (13512233/16777216:ℚ) (7096185886436,7096185886455) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (16657961/16777216:ℚ) (9887572912078,9887572912081) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (16634327/16777216:ℚ) (9865347808677,9865347808681) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (13774377/16777216:ℚ) (7315621737279,7315621737298) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw31,pw26,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-127/128:ℚ) (-63/64:ℚ) pw41.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-127/128:ℚ):ℝ) ((-63/64:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_0000000010001 : Fin 3 → ℚ := ![(1507/65536:ℚ), (3059207/16777216:ℚ), (-837857/1048576:ℚ)]

private def mixed_0000000010001 : ℚ := (51/8192:ℚ)

private def form_0000000010001 : CornerBilinear := cornerBilinearOf 1 shift_0000000010001 mixed_0000000010001

private theorem check_0000000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000010001) (cross:=mixed_0000000010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000010001) (ps:=profiles) box_0000000010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw20,pw43] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_000000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001000 :=
  adaptiveCornerCheck_split box_000000001000 false check_0000000010000 check_0000000010001

private def box_000000001001 : RayRectangle := box_00000000100.half false true

private def pw44 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (14329891/16777216:ℚ) (7788727480824,7788727480840) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (16427043/16777216:ℚ) (9671212989786,9671212989791) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (16603101/16777216:ℚ) (9836011603254,9836011603259) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (14854179/16777216:ℚ) (8245197495852,8245197495866) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (1672939/2097152:ℚ) (6989341205282,6989341205302) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2066155/2097152:ℚ) (9766749096944,9766749096949) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2062613/2097152:ℚ) (9740225231283,9740225231287) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1738475/2097152:ℚ) (7428252228028,7428252228045) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw44,pw26,![pw49,pw50,pw51,pw52]⟩

private def pw53 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-63/64:ℚ) (-31/32:ℚ) pw54.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-63/64:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001001 : Fin 3 → ℚ := ![(6015/262144:ℚ), (764597/4194304:ℚ), (-26185/32768:ℚ)]

private def mixed_000000001001 : ℚ := (101/16384:ℚ)

private def form_000000001001 : CornerBilinear := cornerBilinearOf 1 shift_000000001001 mixed_000000001001

private theorem check_000000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001001) (cross:=mixed_000000001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001001) (ps:=profiles) box_000000001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw19,pw43] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_00000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000100 :=
  adaptiveCornerCheck_split box_00000000100 false check_000000001000 check_000000001001

private def box_00000000101 : RayRectangle := box_0000000010.half true true

private def box_000000001010 : RayRectangle := box_00000000101.half false false

private def box_0000000010100 : RayRectangle := box_000000001010.half true false

private theorem check_0000000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010100 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010100) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(7086352276654,7086352276674),
    (8955486226506,8955486226527),
    (8655380965571,8655380965596)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0000000010101 : RayRectangle := box_000000001010.half true true

private theorem check_0000000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010101 :=
  adaptiveCornerCheck_omitted (r:=box_0000000010101) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(6655154858678,6655154858699),
    (8756226075852,8756226075877),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001010 :=
  adaptiveCornerCheck_split box_000000001010 true check_0000000010100 check_0000000010101

private def box_000000001011 : RayRectangle := box_00000000101.half false true

private def pw55 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (25136983/33554432:ℚ) (6326849016634,6326849016657) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (33525591/33554432:ℚ) (9986380216381,9986380216384) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (33058985/33554432:ℚ) (9766985568800,9766985568805) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (25661271/33554432:ℚ) (6537273847001,6537273847022) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw31,pw55,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (12439849/16777216:ℚ) (6224518809320,6224518809343) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (16634153/16777216:ℚ) (9865184249816,9865184249820) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (16395991/16777216:ℚ) (9642253568262,9642253568267) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (12964137/16777216:ℚ) (6645410123783,6645410123804) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw44,pw55,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_000000001011 : Fin 3 → ℚ := ![(6743/262144:ℚ), (793535/4194304:ℚ), (-103627/131072:ℚ)]

private def mixed_000000001011 : ℚ := (157/16384:ℚ)

private def form_000000001011 : CornerBilinear := cornerBilinearOf 1 shift_000000001011 mixed_000000001011

private theorem check_000000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001011) (cross:=mixed_000000001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001011) (ps:=profiles) box_000000001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw19,pw19,pw65] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_00000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000101 :=
  adaptiveCornerCheck_split box_00000000101 false check_000000001010 check_000000001011

private theorem check_0000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000010 :=
  adaptiveCornerCheck_split box_0000000010 true check_00000000100 check_00000000101

private def box_0000000011 : RayRectangle := box_000000001.half false true

private def pw66 := cornerPower qLo qHi (6091287/8388608:ℚ) (6021720360487,6021720360511) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (8188439/8388608:ℚ) (9624444524260,9624444524266) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8064489/8388608:ℚ) (9394560404833,9394560404840) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (6615575/8388608:ℚ) (6863648223161,6863648223182) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw64.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000000011 : Fin 3 → ℚ := ![(6471/262144:ℚ), (781171/4194304:ℚ), (-833189/1048576:ℚ)]

private def mixed_0000000011 : ℚ := (267/32768:ℚ)

private def form_0000000011 : CornerBilinear := cornerBilinearOf 1 shift_0000000011 mixed_0000000011

private theorem check_0000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000011) (cross:=mixed_0000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000011) (ps:=profiles) box_0000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt3 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw19,pw19,pw43] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_split box_000000001 false check_0000000010 check_0000000011

private theorem check_00000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw71 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw71,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (5834031/8388608:ℚ) (5623644559942,5623644559966) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (7931183/8388608:ℚ) (9149620997701,9149620997709) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (7797457/8388608:ℚ) (8906317740564,8906317740574) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (6882607/8388608:ℚ) (7307910013950,7307910013968) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw55,![pw74,pw75,pw76,pw77]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw78 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw64.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_00000001 : Fin 3 → ℚ := ![(11945/524288:ℚ), (1516877/8388608:ℚ), (-1681723/2097152:ℚ)]

private def mixed_00000001 : ℚ := (723/131072:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 1 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw19,pw19,pw79] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def box_000000100 : RayRectangle := box_00000010.half true false

private def box_0000001000 : RayRectangle := box_000000100.half false false

private def box_00000010000 : RayRectangle := box_0000001000.half true false

private def box_000000100000 : RayRectangle := box_00000010000.half false false

private theorem check_000000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100000 :=
  adaptiveCornerCheck_omitted (r:=box_000000100000) (main:=1) ![⟨(9876458053070,9876458053074),
    (10000000000000,10000000000000),
    (9908301040253,9908301040258)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(6027300907003,6027300907026),
    (8553695213410,8553695213437),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000100001 : RayRectangle := box_00000010000.half false true

private def box_0000001000010 : RayRectangle := box_000000100001.half true false

private def box_00000010000100 : RayRectangle := box_0000001000010.half false false

private theorem check_00000010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000100 :=
  adaptiveCornerCheck_omitted (r:=box_00000010000100) (main:=1) ![⟨(9692210209335,9692210209340),
    (9908301040253,9908301040258),
    (9862225117251,9862225117256)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(6390761206715,6390761206737),
    (8604644665766,8604644665792),
    (8347703019937,8347703019968)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010000101 : RayRectangle := box_0000001000010.half false true

private def pw80 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (6252085/8388608:ℚ) (6275606735067,6275606735090) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (8349237/8388608:ℚ) (9925713726853,9925713726857) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (8231371/8388608:ℚ) (9704545841488,9704545841493) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (6448693/8388608:ℚ) (6591259937368,6591259937389) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw80,pw55,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (12033413/16777216:ℚ) (5905282259859,5905282259883) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (16752005/16777216:ℚ) (9976193354236,9976193354239) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (16409211/16777216:ℚ) (9654578760963,9654578760968) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (12426629/16777216:ℚ) (6214037727974,6214037727997) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw80,pw85,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (23938235/33554432:ℚ) (5855351097126,5855351097150) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (33375419/33554432:ℚ) (9915574241431,9915574241435) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (32684869/33554432:ℚ) (9592381571482,9592381571488) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (24986811/33554432:ℚ) (6267046132656,6267046132679) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw44,pw85,![pw90,pw91,pw92,pw93]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (-125/128:ℚ) (-31/32:ℚ) pw54.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-125/128:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw94.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_00000010000101 : Fin 3 → ℚ := ![(1827/65536:ℚ), (1630985/8388608:ℚ), (-410851/524288:ℚ)]

private def mixed_00000010000101 : ℚ := (51/4096:ℚ)

private def form_00000010000101 : CornerBilinear := cornerBilinearOf 1 shift_00000010000101 mixed_00000010000101

private theorem check_00000010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010000101) (cross:=mixed_00000010000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010000101) (ps:=profiles) box_00000010000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt11 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw19,pw95] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0000001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000010 :=
  adaptiveCornerCheck_split box_0000001000010 false check_00000010000100 check_00000010000101

private def box_0000001000011 : RayRectangle := box_000000100001.half true true

private theorem check_0000001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000011 :=
  adaptiveCornerCheck_omitted (r:=box_0000001000011) (main:=1) ![⟨(9631079216065,9631079216070),
    (9908301040253,9908301040258),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(6027300907003,6027300907026),
    (8451144436577,8451144436606),
    (8138039096533,8138039096566)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100001 :=
  adaptiveCornerCheck_split box_000000100001 true check_0000001000010 check_0000001000011

private theorem check_00000010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010000 :=
  adaptiveCornerCheck_split box_00000010000 false check_000000100000 check_000000100001

private def box_00000010001 : RayRectangle := box_0000001000.half true true

private theorem check_00000010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010001 :=
  adaptiveCornerCheck_omitted (r:=box_00000010001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(5324253436601,5324253436627),
    (8243344026051,8243344026083),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001000 :=
  adaptiveCornerCheck_split box_0000001000 true check_00000010000 check_00000010001

private def box_0000001001 : RayRectangle := box_000000100.half false true

private def box_00000010010 : RayRectangle := box_0000001001.half true false

private def pw96 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (11499169/16777216:ℚ) (5495174027729,5495174027754) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16742049/16777216:ℚ) (9966797712710,9966797712713) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (16288095/16777216:ℚ) (9541878061346,9541878061352) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (12023457/16777216:ℚ) (5897540305638,5897540305662) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw44,pw96,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (22484245/33554432:ℚ) (5301759967595,5301759967621) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32970005/33554432:ℚ) (9725352322834,9725352322839) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (32041707/33554432:ℚ) (9294937417858,9294937417865) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (24581397/33554432:ℚ) (6106648021738,6106648021762) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw7,pw96,![pw101,pw102,pw103,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw105.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010010 : Fin 3 → ℚ := ![(7611/262144:ℚ), (824887/4194304:ℚ), (-818617/1048576:ℚ)]

private def mixed_00000010010 : ℚ := (457/32768:ℚ)

private def form_00000010010 : CornerBilinear := cornerBilinearOf 1 shift_00000010010 mixed_00000010010

private theorem check_00000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010010) (cross:=mixed_00000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010010) (ps:=profiles) box_00000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt12 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw19,pw42] (by decide +kernel) (gx:=gap6Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_00000010011 : RayRectangle := box_0000001001.half true true

private def box_000000100110 : RayRectangle := box_00000010011.half false false

private def box_0000001001100 : RayRectangle := box_000000100110.half true false

private def box_00000010011000 : RayRectangle := box_0000001001100.half false false

private def box_000000100110000 : RayRectangle := box_00000010011000.half false false

private theorem check_000000100110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100110000 :=
  adaptiveCornerCheck_omitted (r:=box_000000100110000) (main:=1) ![⟨(9478877311630,9478877311636),
    (9815995952123,9815995952130),
    (9792823357690,9792823357696)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(5747271556395,5747271556420),
    (8269521322973,8269521323004),
    (8031758343689,8031758343724)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000100110001 : RayRectangle := box_00000010011000.half false true

private def pw106 := cornerPower qLo qHi (247/256:ℚ) (9448544411521,9448544411527) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (11467037/16777216:ℚ) (5470856662237,5470856662263) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (16709917/16777216:ℚ) (9936496510180,9936496510183) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16254691/16777216:ℚ) (9510881010101,9510881010108) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (12056861/16777216:ℚ) (5923530627082,5923530627106) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw106,pw96,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (5498965/8388608:ℚ) (5120397775183,5120397775209) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (8382549/8388608:ℚ) (9988554407551,9988554407554) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8099755/8388608:ℚ) (9459757701019,9459757701025) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (5793877/8388608:ℚ) (5562420664846,5562420664871) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw106,pw111,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (22869811/33554432:ℚ) (5446579501032,5446579501057) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (33355571/33554432:ℚ) (9906229843281,9906229843284) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (32442573/33554432:ℚ) (9479920735523,9479920735530) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (24180531/33554432:ℚ) (5949563494198,5949563494221) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw116,pw96,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (1370727/2097152:ℚ) (5096720325227,5096720325253) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (2091623/2097152:ℚ) (9958245764783,9958245764786) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2020761/2097152:ℚ) (9428842837079,9428842837085) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1452647/2097152:ℚ) (5587870328984,5587870329009) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw116,pw111,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-247/256:ℚ) (-123/128:ℚ) pw126.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-247/256:ℚ):ℝ) ((-123/128:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw127.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100110001 : Fin 3 → ℚ := ![(2043/65536:ℚ), (3387811/16777216:ℚ), (-405281/524288:ℚ)]

private def mixed_000000100110001 : ℚ := (35/2048:ℚ)

private def form_000000100110001 : CornerBilinear := cornerBilinearOf 1 shift_000000100110001 mixed_000000100110001

private theorem check_000000100110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100110001) (cross:=mixed_000000100110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100110001) (ps:=profiles) box_000000100110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw19,pw19,pw64] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_00000010011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011000 :=
  adaptiveCornerCheck_split box_00000010011000 false check_000000100110000 check_000000100110001

private def box_00000010011001 : RayRectangle := box_0000001001100.half false true

private def pw128 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (11370643/16777216:ℚ) (5398145217399,5398145217425) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (16613523/16777216:ℚ) (9845799279666,9845799279670) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (16154477/16777216:ℚ) (9418111574434,9418111574440) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (12157075/16777216:ℚ) (6001755897202,6001755897225) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw128,pw96,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (21803179/33554432:ℚ) (5049488157004,5049488157031) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (33337515/33554432:ℚ) (9897731939924,9897731939928) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (32198485/33554432:ℚ) (9367123851865,9367123851872) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (23376043/33554432:ℚ) (5638899305408,5638899305433) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw128,pw111,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-123/128:ℚ) (-61/64:ℚ) pw137.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-123/128:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010011001 : Fin 3 → ℚ := ![(4131/131072:ℚ), (1696673/8388608:ℚ), (-405035/524288:ℚ)]

private def mixed_00000010011001 : ℚ := (9/512:ℚ)

private def form_00000010011001 : CornerBilinear := cornerBilinearOf 1 shift_00000010011001 mixed_00000010011001

private theorem check_00000010011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010011001) (cross:=mixed_00000010011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010011001) (ps:=profiles) box_00000010011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw19,pw54,pw64] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_0000001001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001100 :=
  adaptiveCornerCheck_split box_0000001001100 false check_00000010011000 check_00000010011001

private def box_0000001001101 : RayRectangle := box_000000100110.half true true

private def box_00000010011010 : RayRectangle := box_0000001001101.half false false

private theorem check_00000010011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011010 :=
  adaptiveCornerCheck_omitted (r:=box_00000010011010) (main:=1) ![⟨(9448544411521,9448544411527),
    (9815995952123,9815995952130),
    (9769611793167,9769611793174)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5373399252710,5373399252736),
    (8085022628927,8085022628962),
    (7816141442623,7816141442661)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010011011 : RayRectangle := box_0000001001101.half false true

private def box_000000100110110 : RayRectangle := box_00000010011011.half false false

private theorem check_000000100110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100110110 :=
  adaptiveCornerCheck_omitted (r:=box_000000100110110) (main:=1) ![⟨(9357761214071,9357761214079),
    (9769611793167,9769611793174),
    (9746361034200,9746361034208)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(5447429961181,5447429961206),
    (8111561594504,8111561594538),
    (7870438077136,7870438077173)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000100110111 : RayRectangle := box_00000010011011.half false true

private def pw138 := cornerPower qLo qHi (245/256:ℚ) (9327572083512,9327572083519) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (21867405/33554432:ℚ) (5073083770012,5073083770039) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (33401741/33554432:ℚ) (9927971600395,9927971600399) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (32265331/33554432:ℚ) (9397964876099,9397964876106) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (23309197/33554432:ℚ) (5613363225547,5613363225572) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw138,pw111,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2616377/4194304:ℚ) (4733111642104,4733111642131) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4189241/4194304:ℚ) (9980874463329,9980874463332) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (4019143/4194304:ℚ) (9346225984494,9346225984501) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2796601/4194304:ℚ) (5260172764666,5260172764692) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw138,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1304177/2097152:ℚ) (4710128343529,4710128343556) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2090609/2097152:ℚ) (9950595177224,9950595177227) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2005391/2097152:ℚ) (9315428472547,9315428472555) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (1402481/2097152:ℚ) (5285120214195,5285120214221) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw128,pw143,![pw148,pw149,pw150,pw151]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-245/256:ℚ) (-61/64:ℚ) pw137.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-245/256:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw152 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw152.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100110111 : Fin 3 → ℚ := ![(137/4096:ℚ), (865293/4194304:ℚ), (-401811/524288:ℚ)]

private def mixed_000000100110111 : ℚ := (21/1024:ℚ)

private def form_000000100110111 : CornerBilinear := cornerBilinearOf 1 shift_000000100110111 mixed_000000100110111

private theorem check_000000100110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100110111) (cross:=mixed_000000100110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100110111) (ps:=profiles) box_000000100110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw19,pw54,pw94] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_00000010011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011011 :=
  adaptiveCornerCheck_split box_00000010011011 false check_000000100110110 check_000000100110111

private theorem check_0000001001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001101 :=
  adaptiveCornerCheck_split box_0000001001101 false check_00000010011010 check_00000010011011

private theorem check_000000100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100110 :=
  adaptiveCornerCheck_split box_000000100110 true check_0000001001100 check_0000001001101

private def box_000000100111 : RayRectangle := box_00000010011.half false true

private def pw153 := cornerPower qLo qHi (2576263/4194304:ℚ) (4618611682537,4618611682564) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (4149127/4194304:ℚ) (9829821734452,9829821734456) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (3977337/4194304:ℚ) (9192610412893,9192610412901) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (2838407/4194304:ℚ) (5385347859195,5385347859221) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw143,![pw153,pw154,pw155,pw156]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (-61/64:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-61/64:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap19Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw152.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000100111 : Fin 3 → ℚ := ![(4273/131072:ℚ), (1715015/8388608:ℚ), (-806785/1048576:ℚ)]

private def mixed_000000100111 : ℚ := (313/16384:ℚ)

private def form_000000100111 : CornerBilinear := cornerBilinearOf 1 shift_000000100111 mixed_000000100111

private theorem check_000000100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000100111) (cross:=mixed_000000100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000100111) (ps:=profiles) box_000000100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt19 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw105,pw19,pw54,pw64] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_00000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010011 :=
  adaptiveCornerCheck_split box_00000010011 false check_000000100110 check_000000100111

private theorem check_0000001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001001 :=
  adaptiveCornerCheck_split box_0000001001 true check_00000010010 check_00000010011

private theorem check_000000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000100 :=
  adaptiveCornerCheck_split box_000000100 false check_0000001000 check_0000001001

private def box_000000101 : RayRectangle := box_00000010.half true true

private def box_0000001010 : RayRectangle := box_000000101.half false false

private def box_00000010100 : RayRectangle := box_0000001010.half true false

private theorem check_00000010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010100 :=
  adaptiveCornerCheck_omitted (r:=box_00000010100) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(4560896427484,4560896427511),
    (7816141442623,7816141442661),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010101 : RayRectangle := box_0000001010.half true true

private theorem check_00000010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010101 :=
  adaptiveCornerCheck_omitted (r:=box_00000010101) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(3842044763828,3842044763856),
    (7371682281898,7371682281942),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001010 :=
  adaptiveCornerCheck_split box_0000001010 true check_00000010100 check_00000010101

private def box_0000001011 : RayRectangle := box_000000101.half false true

private def box_00000010110 : RayRectangle := box_0000001011.half true false

private def box_000000101100 : RayRectangle := box_00000010110.half false false

private theorem check_000000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000000101100) (main:=1) ![⟨(9387986332496,9387986332503),
    (9815995952123,9815995952130),
    (9723070854223,9723070854231)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(4842040359606,4842040359633),
    (7924470231221,7924470231258),
    (7371682281898,7371682281942)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101101 : RayRectangle := box_00000010110.half false true

private def box_0000001011010 : RayRectangle := box_000000101101.half true false

private def box_00000010110100 : RayRectangle := box_0000001011010.half false false

private def box_000000101101000 : RayRectangle := box_00000010110100.half false false

private theorem check_000000101101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101000 :=
  adaptiveCornerCheck_omitted (r:=box_000000101101000) (main:=1) ![⟨(9237220924104,9237220924112),
    (9723070854223,9723070854231),
    (9699741024425,9699741024433)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4560896427484,4560896427511),
    (7596218781107,7596218781148),
    (7371682281898,7371682281942)⟩,⟨(5153559756115,5153559756141),
    (7951388489560,7951388489596),
    (7706736735661,7706736735700)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101101001 : RayRectangle := box_00000010110100.half false true

private def pw157 := cornerPower qLo qHi (243/256:ℚ) (9207176050528,9207176050536) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2600331/4194304:ℚ) (4687186361164,4687186361191) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (4173195/4194304:ℚ) (9920349858661,9920349858664) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (4002421/4194304:ℚ) (9284668493169,9284668493176) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2813323/4194304:ℚ) (5310111201332,5310111201358) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw157,pw143,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (19868211/33554432:ℚ) (4357893339112,4357893339140) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (33499699/33554432:ℚ) (9974158896193,9974158896196) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (31905229/33554432:ℚ) (9232265819725,9232265819733) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (21572147/33554432:ℚ) (4964946915272,4964946915298) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw157,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (10369233/16777216:ℚ) (4664286460816,4664286460843) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (16660689/16777216:ℚ) (9890139475595,9890139475599) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (15976239/16777216:ℚ) (9253945160819,9253945160826) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (11286737/16777216:ℚ) (5335146421526,5335146421552) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw167,pw143,![pw168,pw169,pw170,pw171]⟩

private def pw172 := cornerPower qLo qHi (19804077/33554432:ℚ) (4335618491156,4335618491183) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (33435565/33554432:ℚ) (9943910706839,9943910706842) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (31838291/33554432:ℚ) (9201584679102,9201584679110) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (21639085/33554432:ℚ) (4989387228335,4989387228362) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw167,pw162,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-243/256:ℚ) (-121/128:ℚ) pw176.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-243/256:ℚ):ℝ) ((-121/128:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw176 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw177 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw177.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw177 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101101001 : Fin 3 → ℚ := ![(1157/32768:ℚ), (1764089/8388608:ℚ), (-398485/524288:ℚ)]

private def mixed_000000101101001 : ℚ := (3/128:ℚ)

private def form_000000101101001 : CornerBilinear := cornerBilinearOf 1 shift_000000101101001 mixed_000000101101001

private theorem check_000000101101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101101001) (cross:=mixed_000000101101001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101101001) (ps:=profiles) box_000000101101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw19,pw54,pw105] (by decide +kernel) (gx:=gap20Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_00000010110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110100 :=
  adaptiveCornerCheck_split box_00000010110100 false check_000000101101000 check_000000101101001

private def box_00000010110101 : RayRectangle := box_0000001011010.half false true

private def pw178 := cornerPower qLo qHi (4918953/8388608:ℚ) (4291196358899,4291196358927) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (8326825/8388608:ℚ) (9883517527950,9883517527953) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (7926103/8388608:ℚ) (9140334189770,9140334189778) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (5443241/8388608:ℚ) (5038401693570,5038401693596) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw162,![pw178,pw179,pw180,pw181]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-121/128:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-121/128:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000010110101 : Fin 3 → ℚ := ![(2325/65536:ℚ), (441355/2097152:ℚ), (-99591/131072:ℚ)]

private def mixed_00000010110101 : ℚ := (97/4096:ℚ)

private def form_00000010110101 : CornerBilinear := cornerBilinearOf 1 shift_00000010110101 mixed_00000010110101

private theorem check_00000010110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010110101) (cross:=mixed_00000010110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010110101) (ps:=profiles) box_00000010110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw19,pw54,pw105] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_0000001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011010 :=
  adaptiveCornerCheck_split box_0000001011010 false check_00000010110100 check_00000010110101

private def box_0000001011011 : RayRectangle := box_000000101101.half true true

private def box_00000010110110 : RayRectangle := box_0000001011011.half false false

private theorem check_00000010110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110110 :=
  adaptiveCornerCheck_omitted (r:=box_00000010110110) (main:=1) ![⟨(9207176050528,9207176050536),
    (9723070854223,9723070854231),
    (9676371313717,9676371313726)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(4794752799257,4794752799284),
    (7761575861093,7761575861132),
    (7484547983565,7484547983607)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00000010110111 : RayRectangle := box_0000001011011.half false true

private def box_000000101101110 : RayRectangle := box_00000010110111.half false false

private theorem check_000000101101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101110 :=
  adaptiveCornerCheck_omitted (r:=box_000000101101110) (main:=1) ![⟨(9117258399952,9117258399961),
    (9676371313717,9676371313726),
    (9652961488704,9652961488714)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(4865748314307,4865748314333),
    (7788892554424,7788892554463),
    (7540530056249,7540530056291)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000000101101111 : RayRectangle := box_00000010110111.half false true

private def pw182 := cornerPower qLo qHi (241/256:ℚ) (9087358276476,9087358276484) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2467493/4194304:ℚ) (4313386146146,4313386146174) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (4171429/4194304:ℚ) (9913696908940,9913696908944) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3971419/4194304:ℚ) (9170940790902,9170940790910) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2713253/4194304:ℚ) (5013872172677,5013872172703) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw182,pw162,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (9403799/16777216:ℚ) (3994976079763,3994976079791) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (16743831/16777216:ℚ) (9968479175443,9968479175446) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (15827561/16777216:ℚ) (9117821747366,9117821747375) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (10386839/16777216:ℚ) (4676844847175,4676844847202) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw182,pw187,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (18743523/33554432:ℚ) (3973425682248,3973425682276) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (33423587/33554432:ℚ) (9938265155772,9938265155775) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (31588125/33554432:ℚ) (9087254773075,9087254773084) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (20840675/33554432:ℚ) (4700773772805,4700773772832) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw187,![pw192,pw193,pw194,pw195]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (-241/256:ℚ) (-15/16:ℚ) pw16.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-241/256:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw196 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-19/32:ℚ) (-9/16:ℚ) pw196.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-19/32:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000101101111 : Fin 3 → ℚ := ![(2487/65536:ℚ), (3607777/16777216:ℚ), (-394321/524288:ℚ)]

private def mixed_000000101101111 : ℚ := (57/2048:ℚ)

private def form_000000101101111 : CornerBilinear := cornerBilinearOf 1 shift_000000101101111 mixed_000000101101111

private theorem check_000000101101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000101101111) (cross:=mixed_000000101101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000101101111) (ps:=profiles) box_000000101101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw177,pw19,pw54,pw127] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_00000010110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110111 :=
  adaptiveCornerCheck_split box_00000010110111 false check_000000101101110 check_000000101101111

private theorem check_0000001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011011 :=
  adaptiveCornerCheck_split box_0000001011011 false check_00000010110110 check_00000010110111

private theorem check_000000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101101 :=
  adaptiveCornerCheck_split box_000000101101 true check_0000001011010 check_0000001011011

private theorem check_00000010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010110 :=
  adaptiveCornerCheck_split box_00000010110 false check_000000101100 check_000000101101

private def box_00000010111 : RayRectangle := box_0000001011.half true true

private theorem check_00000010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010111 :=
  adaptiveCornerCheck_omitted (r:=box_00000010111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(4195786660534,4195786660562),
    (7596218781107,7596218781148),
    (6907329645557,6907329645606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0000001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001011 :=
  adaptiveCornerCheck_split box_0000001011 true check_00000010110 check_00000010111

private theorem check_000000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000101 :=
  adaptiveCornerCheck_split box_000000101 false check_0000001010 check_0000001011

private theorem check_00000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_split box_00000010 true check_000000100 check_000000101

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def pw197 := cornerPower qLo qHi (1223961/2097152:ℚ) (4259287717620,4259287717647) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2010393/2097152:ℚ) (9352282339081,9352282339088) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1921767/2097152:ℚ) (8707303374210,8707303374221) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1486105/2097152:ℚ) (5793228434594,5793228434618) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw143,![pw197,pw198,pw199,pw200]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw152.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000110 : Fin 3 → ℚ := ![(2083/65536:ℚ), (845845/4194304:ℚ), (-405863/524288:ℚ)]

private def mixed_000000110 : ℚ := (287/16384:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 1 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt29 pt14 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw19,pw54,pw65] (by decide +kernel) (gx:=gap8Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def box_0000001110 : RayRectangle := box_000000111.half false false

private def box_00000011100 : RayRectangle := box_0000001110.half true false

private def pw201 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (10048351/16777216:ℚ) (4437594008878,4437594008905) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (16339807/16777216:ℚ) (9589937291304,9589937291310) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (15641761/16777216:ℚ) (8948759876033,8948759876042) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (11621215/16777216:ℚ) (5587900051138,5587900051162) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw201,pw143,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (9115491/16777216:ℚ) (3802597037998,3802597038026) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (16455523/16777216:ℚ) (9697801906580,9697801906585) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (15526045/16777216:ℚ) (8844059575829,8844059575840) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (10688355/16777216:ℚ) (4893843043452,4893843043479) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw201,pw187,![pw206,pw207,pw208,pw209]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw43.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap27Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw196.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw196 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00000011100 : Fin 3 → ℚ := ![(2437/65536:ℚ), (1788875/8388608:ℚ), (-792175/1048576:ℚ)]

private def mixed_00000011100 : ℚ := (861/32768:ℚ)

private def form_00000011100 : CornerBilinear := cornerBilinearOf 1 shift_00000011100 mixed_00000011100

private theorem check_00000011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000011100) (cross:=mixed_00000011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000011100) (ps:=profiles) box_00000011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw19,pw54,pw94] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_00000011101 : RayRectangle := box_0000001110.half true true

private def box_000000111010 : RayRectangle := box_00000011101.half false false

private def box_0000001110100 : RayRectangle := box_000000111010.half true false

private def pw210 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (17813363/33554432:ℚ) (3665464471462,3665464471490) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (33542003/33554432:ℚ) (9994129727901,9994129727904) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (31469709/33554432:ℚ) (9033320907498,9033320907507) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (19910515/33554432:ℚ) (4372609297648,4372609297675) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw210,![pw211,pw212,pw213,pw214]⟩

private def pw215 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (9243619/16777216:ℚ) (3887660219345,3887660219372) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (16583651/16777216:ℚ) (9817755017276,9817755017280) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (15660061/16777216:ℚ) (8965359408292,8965359408301) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (10554339/16777216:ℚ) (4796944685390,4796944685417) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw215,pw187,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (17557339/33554432:ℚ) (3582316892932,3582316892960) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (33285979/33554432:ℚ) (9873491767036,9873491767040) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (31201445/33554432:ℚ) (8911576042162,8911576042172) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (20178779/33554432:ℚ) (4466353514256,4466353514283) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw215,pw210,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-59/64:ℚ) pw224.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-59/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw224 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw225 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw225.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw225 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001110100 : Fin 3 → ℚ := ![(10557/262144:ℚ), (3682639/16777216:ℚ), (-97553/131072:ℚ)]

private def mixed_0000001110100 : ℚ := (261/8192:ℚ)

private def form_0000001110100 : CornerBilinear := cornerBilinearOf 1 shift_0000001110100 mixed_0000001110100

private theorem check_0000001110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001110100) (cross:=mixed_0000001110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001110100) (ps:=profiles) box_0000001110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw19,pw54,pw127] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_0000001110101 : RayRectangle := box_000000111010.half true true

private theorem check_0000001110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110101 :=
  adaptiveCornerCheck_omitted (r:=box_0000001110101) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(4286008282830,4286008282858),
    (7484547983565,7484547983607),
    (7142184228789,7142184228836)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111010 :=
  adaptiveCornerCheck_split box_000000111010 true check_0000001110100 check_0000001110101

private def box_000000111011 : RayRectangle := box_00000011101.half false true

private def pw226 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (16629749/33554432:ℚ) (3287014950626,3287014950654) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33406965/33554432:ℚ) (9930432724122,9930432724125) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (31080459/33554432:ℚ) (8856869302390,8856869302400) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (19251189/33554432:ℚ) (4145345173770,4145345173797) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw215,pw226,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (16374063/33554432:ℚ) (3207274200051,3207274200079) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (33151279/33554432:ℚ) (9810238727811,9810238727815) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (30811857/33554432:ℚ) (8735859490912,8735859490923) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (19519791/33554432:ℚ) (4237389424143,4237389424171) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw201,pw226,![pw231,pw232,pw233,pw234]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw43.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw235.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111011 : Fin 3 → ℚ := ![(5509/131072:ℚ), (3730619/16777216:ℚ), (-775283/1048576:ℚ)]

private def mixed_000000111011 : ℚ := (285/8192:ℚ)

private def form_000000111011 : CornerBilinear := cornerBilinearOf 1 shift_000000111011 mixed_000000111011

private theorem check_000000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111011) (cross:=mixed_000000111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111011) (ps:=profiles) box_000000111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt44 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw196,pw19,pw16,pw127] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_00000011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011101 :=
  adaptiveCornerCheck_split box_00000011101 false check_000000111010 check_000000111011

private theorem check_0000001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001110 :=
  adaptiveCornerCheck_split box_0000001110 true check_00000011100 check_00000011101

private def box_0000001111 : RayRectangle := box_000000111.half false true

private def pw236 := cornerPower qLo qHi (15862825/33554432:ℚ) (3050013543841,3050013543868) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (32640041/33554432:ℚ) (9571537921609,9571537921615) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (30274519/33554432:ℚ) (8495629047370,8495629047382) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (20057129/33554432:ℚ) (4423752275629,4423752275657) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw226,![pw236,pw237,pw238,pw239]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap33Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw235.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000001111 : Fin 3 → ℚ := ![(10701/262144:ℚ), (3677029/16777216:ℚ), (-1564935/2097152:ℚ)]

private def mixed_0000001111 : ℚ := (261/8192:ℚ)

private def form_0000001111 : CornerBilinear := cornerBilinearOf 1 shift_0000001111 mixed_0000001111

private theorem check_0000001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001111) (cross:=mixed_0000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001111) (ps:=profiles) box_0000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt45 pt38 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw19,pw16,pw94] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000111 :=
  adaptiveCornerCheck_split box_000000111 false check_0000001110 check_0000001111

private theorem check_00000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_split box_00000011 true check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw240 := cornerPower qLo qHi (28853177/33554432:ℚ) (7872194203947,7872194203963) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (29867079/33554432:ℚ) (8315125865801,8315125865814) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (37241785/33554432:ℚ) (11796904079508,11796904079525) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw240,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (13819867/33554432:ℚ) (2451317083549,2451317083575) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (30597083/33554432:ℚ) (8639542858724,8639542858736) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (28123173/33554432:ℚ) (7558858963934,7558858963952) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (22208475/33554432:ℚ) (5199066136406,5199066136432) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw55,pw226,![pw243,pw244,pw245,pw246]⟩

private def pw247 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw235.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw248 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(72177/2097152:ℚ), (3413923/16777216:ℚ), (-1634201/2097152:ℚ)]

private def mixed_000001 : ℚ := (17983/1048576:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw54,pw248] (by decide +kernel) (gx:=gap7Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw249 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw226,pw0,![pw249,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (4873809/16777216:ℚ) (1409647994597,1409647994619) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (13262417/16777216:ℚ) (6889373650625,6889373650645) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (11903407/16777216:ℚ) (5804482925792,5804482925816) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw226,pw226,![pw252,pw253,pw254,pw253]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw235.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw255 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_00001 : Fin 3 → ℚ := ![(374529/2097152:ℚ), (5228035/16777216:ℚ), (-4763693/8388608:ℚ)]

private def mixed_00001 : ℚ := (627003/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw16,pw43,pw255] (by decide +kernel) (gx:=gap35Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private def box_0001000000 : RayRectangle := box_000100000.half false false

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_omitted (r:=box_0001000000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(2851796025968,2851796025995),
    (6907329645557,6907329645606),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def box_00010000010 : RayRectangle := box_0001000001.half true false

private theorem check_00010000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000010 :=
  adaptiveCornerCheck_omitted (r:=box_00010000010) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3499936163738,3499936163766),
    (7142184228789,7142184228836),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010000011 : RayRectangle := box_0001000001.half true true

private theorem check_00010000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000011 :=
  adaptiveCornerCheck_omitted (r:=box_00010000011) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2851796025968,2851796025995),
    (6666666666663,6666666666715),
    (5904169184603,5904169184663)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_split box_0001000001 true check_00010000010 check_00010000011

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half false true

private def box_0001000010 : RayRectangle := box_000100001.half false false

private def box_00010000100 : RayRectangle := box_0001000010.half true false

private def box_000100001000 : RayRectangle := box_00010000100.half false false

private theorem check_000100001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001000 :=
  adaptiveCornerCheck_omitted (r:=box_000100001000) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3009222285514,3009222285541),
    (6666666666663,6666666666715),
    (6165745954114,6165745954171)⟩,⟨(3755416155714,3755416155741),
    (7257576926331,7257576926376),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001001 : RayRectangle := box_00010000100.half false true

private def box_0001000010010 : RayRectangle := box_000100001001.half true false

private def pw256 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1963079/4194304:ℚ) (3001945424159,3001945424186) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (4191303/4194304:ℚ) (9988662059340,9988662059343) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (3869625/4194304:ℚ) (8801172607857,8801172607867) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (2290759/4194304:ℚ) (3834080728418,3834080728446) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw215,pw256,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (15449295/33554432:ℚ) (2924955672113,2924955672140) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (33275087/33554432:ℚ) (9868371477864,9868371477868) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (30688049/33554432:ℚ) (8680288968632,8680288968643) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (18595023/33554432:ℚ) (3923646166220,3923646166248) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw201,pw256,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw265.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001000010010 : Fin 3 → ℚ := ![(6021/131072:ℚ), (3849075/16777216:ℚ), (-190119/262144:ℚ)]

private def mixed_0001000010010 : ℚ := (349/8192:ℚ)

private def form_0001000010010 : CornerBilinear := cornerBilinearOf 1 shift_0001000010010 mixed_0001000010010

private theorem check_0001000010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000010010) (cross:=mixed_0001000010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000010010) (ps:=profiles) box_0001000010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt51 pt45 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw235,pw19,pw16,pw177] (by decide +kernel) (gx:=gap30Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_0001000010011 : RayRectangle := box_000100001001.half true true

private theorem check_0001000010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010011 :=
  adaptiveCornerCheck_omitted (r:=box_0001000010011) (main:=1) ![⟨(8672578755516,8672578755527),
    (9535302314482,9535302314493),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(3755416155714,3755416155741),
    (7142184228789,7142184228836),
    (6787754984220,6787754984271)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001001 :=
  adaptiveCornerCheck_split box_000100001001 true check_0001000010010 check_0001000010011

private theorem check_00010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000100 :=
  adaptiveCornerCheck_split box_00010000100 false check_000100001000 check_000100001001

private def box_00010000101 : RayRectangle := box_0001000010.half true true

private theorem check_00010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000101 :=
  adaptiveCornerCheck_omitted (r:=box_00010000101) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3169748692871,3169748692899),
    (6907329645557,6907329645606),
    (6165745954114,6165745954171)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000010 :=
  adaptiveCornerCheck_split box_0001000010 true check_00010000100 check_00010000101

private def box_0001000011 : RayRectangle := box_000100001.half false true

private def box_00010000110 : RayRectangle := box_0001000011.half true false

private def pw266 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (14527237/33554432:ℚ) (2653139862468,2653139862495) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (33401605/33554432:ℚ) (9927907531269,9927907531272) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (30561531/33554432:ℚ) (8623637402689,8623637402700) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (17672965/33554432:ℚ) (3619780946143,3619780946171) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw201,pw266,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower qLo qHi (7008777/16777216:ℚ) (2507125844996,2507125845023) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (16445961/16777216:ℚ) (9688871822935,9688871822940) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (15011319/16777216:ℚ) (8383872401210,8383872401223) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (9105929/16777216:ℚ) (3796276781774,3796276781802) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw266,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw275.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw275 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000110 : Fin 3 → ℚ := ![(12745/262144:ℚ), (3911529/16777216:ℚ), (-753155/1048576:ℚ)]

private def mixed_00010000110 : ℚ := (1555/32768:ℚ)

private def form_00010000110 : CornerBilinear := cornerBilinearOf 1 shift_00010000110 mixed_00010000110

private theorem check_00010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000110) (cross:=mixed_00010000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000110) (ps:=profiles) box_00010000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt53 pt46 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw235,pw19,pw16,pw152] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_00010000111 : RayRectangle := box_0001000011.half true true

private def box_000100001110 : RayRectangle := box_00010000111.half false false

private theorem check_000100001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001110 :=
  adaptiveCornerCheck_omitted (r:=box_000100001110) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(3416259908262,3416259908290),
    (7025453282430,7025453282478),
    (6419674209098,6419674209153)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100001111 : RayRectangle := box_00010000111.half false true

private def pw276 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (14272363/33554432:ℚ) (2579742259310,2579742259337) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (33146731/33554432:ℚ) (9808105676473,9808105676477) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (30292117/33554432:ℚ) (8503457472782,8503457472794) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (17942379/33554432:ℚ) (3707630602458,3707630602486) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw276,pw266,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (3109573/8388608:ℚ) (2074428016601,2074428016626) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (8352453/8388608:ℚ) (9931774093646,9931774093649) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (7507259/8388608:ℚ) (8386704354625,8386704354638) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (4027077/8388608:ℚ) (3125161776864,3125161776891) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw276,pw281,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (12184523/33554432:ℚ) (2007749112706,2007749112731) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (33156043/33554432:ℚ) (9812473268590,9812473268595) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (29758517/33554432:ℚ) (8267272695253,8267272695266) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (16378827/33554432:ℚ) (3208753333411,3208753333438) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw281,![pw286,pw287,pw288,pw289]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw18.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw290 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw290.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw290 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100001111 : Fin 3 → ℚ := ![(14615/262144:ℚ), (4101929/16777216:ℚ), (-726215/1048576:ℚ)]

private def mixed_000100001111 : ℚ := (65/1024:ℚ)

private def form_000100001111 : CornerBilinear := cornerBilinearOf 1 shift_000100001111 mixed_000100001111

private theorem check_000100001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001111) (cross:=mixed_000100001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001111) (ps:=profiles) box_000100001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt56 pt54 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw275,pw19,pw43,pw196] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private theorem check_00010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000111 :=
  adaptiveCornerCheck_split box_00010000111 false check_000100001110 check_000100001111

private theorem check_0001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000011 :=
  adaptiveCornerCheck_split box_0001000011 true check_00010000110 check_00010000111

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_split box_000100001 false check_0001000010 check_0001000011

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_omitted (r:=box_000100010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100011 : RayRectangle := box_00010001.half false true

private def box_0001000110 : RayRectangle := box_000100011.half true false

private theorem check_0001000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000110 :=
  adaptiveCornerCheck_omitted (r:=box_0001000110) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001000111 : RayRectangle := box_000100011.half true true

private theorem check_0001000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000111 :=
  adaptiveCornerCheck_omitted (r:=box_0001000111) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_split box_000100011 true check_0001000110 check_0001000111

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def box_00010010 : RayRectangle := box_0001001.half false false

private def box_000100100 : RayRectangle := box_00010010.half true false

private def pw291 := cornerPower qLo qHi (14840917/33554432:ℚ) (2744510990910,2744510990937) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (31618133/33554432:ℚ) (9100941056686,9100941056695) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (29199275/33554432:ℚ) (8022383410920,8022383410935) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (21132373/33554432:ℚ) (4805482012482,4805482012509) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw26,pw226,![pw291,pw292,pw293,pw294]⟩

private def pw295 := cornerPower qLo qHi (5585249/16777216:ℚ) (1749441008503,1749441008527) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (16071009/16777216:ℚ) (9341100594449,9341100594456) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (14337695/16777216:ℚ) (7795451501487,7795451501503) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (8730977/16777216:ℚ) (3551519551644,3551519551672) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw26,pw281,![pw295,pw296,pw297,pw298]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw290.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw290 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100100 : Fin 3 → ℚ := ![(7275/131072:ℚ), (4061569/16777216:ℚ), (-367697/524288:ℚ)]

private def mixed_000100100 : ℚ := (7883/131072:ℚ)

private def form_000100100 : CornerBilinear := cornerBilinearOf 1 shift_000100100 mixed_000100100

private theorem check_000100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100100) (cross:=mixed_000100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100100) (ps:=profiles) box_000100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw235,pw19,pw43,pw127] (by decide +kernel) (gx:=gap3Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private def box_000100101 : RayRectangle := box_00010010.half true true

private def box_0001001010 : RayRectangle := box_000100101.half false false

private def box_00010010100 : RayRectangle := box_0001001010.half true false

private def pw299 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (10366103/33554432:ℚ) (1554018377347,1554018377370) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (33434775/33554432:ℚ) (9943538322309,9943538322312) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (29479785/33554432:ℚ) (8144877643216,8144877643231) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (14560407/33554432:ℚ) (2662747827838,2662747827864) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw299,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (11677291/33554432:ℚ) (1876898750026,1876898750050) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (32648811/33554432:ℚ) (9575614386822,9575614386828) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (29217173/33554432:ℚ) (8030178708301,8030178708316) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16920171/33554432:ℚ) (3378462458070,3378462458097) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw304,pw281,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (9861789/33554432:ℚ) (1435906488994,1435906489016) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (32930461/33554432:ℚ) (9706870980272,9706870980277) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (28935523/33554432:ℚ) (7907833234689,7907833234705) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (15104669/33554432:ℚ) (2822218878467,2822218878494) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw304,pw299,![pw309,pw310,pw311,pw312]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw65.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw313 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw313.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw313 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010010100 : Fin 3 → ℚ := ![(8641/131072:ℚ), (4338947/16777216:ℚ), (-172035/262144:ℚ)]

private def mixed_00010010100 : ℚ := (1459/16384:ℚ)

private def form_00010010100 : CornerBilinear := cornerBilinearOf 1 shift_00010010100 mixed_00010010100

private theorem check_00010010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010010100) (cross:=mixed_00010010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010010100) (ps:=profiles) box_00010010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw19,pw43,pw225] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private def box_00010010101 : RayRectangle := box_0001001010.half true true

private theorem check_00010010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010101 :=
  adaptiveCornerCheck_omitted (r:=box_00010010101) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001010 :=
  adaptiveCornerCheck_split box_0001001010 true check_00010010100 check_00010010101

private def box_0001001011 : RayRectangle := box_000100101.half false true

private def pw314 := cornerPower qLo qHi (8065277/33554432:ℚ) (1044001709501,1044001709519) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (33231101/33554432:ℚ) (9847703795539,9847703795543) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (28634883/33554432:ℚ) (7778005274978,7778005274994) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (13308157/33554432:ℚ) (2309023639206,2309023639232) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw304,pw247,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower qLo qHi (7565961/33554432:ℚ) (943431288629,943431288647) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (32731785/33554432:ℚ) (9614213993693,9614213993699) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (28085623/33554432:ℚ) (7542868863510,7542868863527) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (13857417/33554432:ℚ) (2461882081794,2461882081820) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw26,pw247,![pw318,pw319,pw320,pw321]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw42.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw322 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw322.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001001011 : Fin 3 → ℚ := ![(19963/262144:ℚ), (4540691/16777216:ℚ), (-1312983/2097152:ℚ)]

private def mixed_0001001011 : ℚ := (7477/65536:ℚ)

private def form_0001001011 : CornerBilinear := cornerBilinearOf 1 shift_0001001011 mixed_0001001011

private theorem check_0001001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001011) (cross:=mixed_0001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001011) (ps:=profiles) box_0001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt63 pt59 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw290,pw19,pw18,pw225] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_000100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100101 :=
  adaptiveCornerCheck_split box_000100101 false check_0001001010 check_0001001011

private theorem check_00010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010010 :=
  adaptiveCornerCheck_split box_00010010 true check_000100100 check_000100101

private def box_00010011 : RayRectangle := box_0001001.half false true

private def pw323 := cornerPower qLo qHi (6570813/33554432:ℚ) (754465285709,754465285725) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (31736637/33554432:ℚ) (9155063532261,9155063532269) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (26983619/33554432:ℚ) (7079193477797,7079193477817) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (14959421/33554432:ℚ) (2779326136418,2779326136445) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw55,pw247,![pw323,pw324,pw325,pw326]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw322.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010011 : Fin 3 → ℚ := ![(39665/524288:ℚ), (4468023/16777216:ℚ), (-1371963/2097152:ℚ)]

private def mixed_00010011 : ℚ := (12951/131072:ℚ)

private def form_00010011 : CornerBilinear := cornerBilinearOf 1 shift_00010011 mixed_00010011

private theorem check_00010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010011) (cross:=mixed_00010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010011) (ps:=profiles) box_00010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt64 pt48 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw265,pw19,pw18,pw105] (by decide +kernel) (gx:=gap5Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_split box_0001001 false check_00010010 check_00010011

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_omitted (r:=box_000101000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101001 : RayRectangle := box_00010100.half false true

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_omitted (r:=box_000101001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1339159542896,1339159542917),
    (5634096291049,5634096291111),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def box_000101010 : RayRectangle := box_00010101.half false false

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_omitted (r:=box_000101010) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101011 : RayRectangle := box_00010101.half false true

private def box_0001010110 : RayRectangle := box_000101011.half true false

private theorem check_0001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010110 :=
  adaptiveCornerCheck_omitted (r:=box_0001010110) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010111 : RayRectangle := box_000101011.half true true

private theorem check_0001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010111 :=
  adaptiveCornerCheck_omitted (r:=box_0001010111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(2112786109142,2112786109167),
    (6165745954114,6165745954171),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_split box_000101011 true check_0001010110 check_0001010111

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_omitted (r:=box_000101100) (main:=1) ![⟨(9027666856548,9027666856557),
    (10000000000000,10000000000000),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(527515193131,527515193144),
    (4444444444440,4444444444509),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011 : RayRectangle := box_000101101.half false true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_omitted (r:=box_00010111) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(1111111111109,1111111111128),
    (5634096291049,5634096291111),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw327 := cornerPower qLo qHi (20857/262144:ℚ) (180996265611,180996265619) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (217465/262144:ℚ) (7436685526738,7436685526756) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (175751/262144:ℚ) (5306201716084,5306201716109) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (151929/262144:ℚ) (4212341608723,4212341608750) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw226,pw247,![pw327,pw328,pw329,pw330]⟩

private def shift_000110 : Fin 3 → ℚ := ![(464319/4194304:ℚ), (1227255/4194304:ℚ), (-1270677/2097152:ℚ)]

private def mixed_000110 : ℚ := (42783/262144:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt65 pt50 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw275,pw54,pw65,pw42] (by decide +kernel) (gx:=gap35Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half false false

private def box_00011100 : RayRectangle := box_0001110.half true false

private def pw331 := cornerPower qLo qHi (1557323/16777216:ℚ) (231088276138,231088276147) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (16237387/16777216:ℚ) (9494838502107,9494838502114) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (13122741/16777216:ℚ) (6774728406229,6774728406250) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (5751627/16777216:ℚ) (1832756130019,1832756130043) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw55,pw78,![pw331,pw332,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (4599293/33554432:ℚ) (428631558715,428631558727) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (29765117/33554432:ℚ) (8270179006185,8270179006199) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (24760835/33554432:ℚ) (6177451575228,6177451575251) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (17182205/33554432:ℚ) (3461763323411,3461763323439) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw143,pw247,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (635845/16777216:ℚ) (55870687206,55870687211) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (15315909/16777216:ℚ) (8655093245248,8655093245260) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (11947067/16777216:ℚ) (5838262984061,5838262984085) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (6927301/16777216:ℚ) (2461089477269,2461089477296) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw143,pw78,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw343.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw343 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw344 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_00011100 : Fin 3 → ℚ := ![(47845/262144:ℚ), (6149343/16777216:ℚ), (-587631/2097152:ℚ)]

private def mixed_00011100 : ℚ := (32141/65536:ℚ)

private def form_00011100 : CornerBilinear := cornerBilinearOf 1 shift_00011100 mixed_00011100

private theorem check_00011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011100) (cross:=mixed_00011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011100) (ps:=profiles) box_00011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw344,pw54,pw42,pw225] (by decide +kernel) (gx:=gap25Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_00011101 : RayRectangle := box_0001110.half true true

private def box_000111010 : RayRectangle := box_00011101.half true false

private theorem check_000111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111010 :=
  adaptiveCornerCheck_omitted (r:=box_000111010) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(2398568731244,2398568731270),
    (6666666666663,6666666666715),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000111011 : RayRectangle := box_00011101.half true true

private theorem check_000111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111011 :=
  adaptiveCornerCheck_omitted (r:=box_000111011) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(1840611287094,1840611287117),
    (6165745954114,6165745954171),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011101 :=
  adaptiveCornerCheck_split box_00011101 true check_000111010 check_000111011

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_split box_0001110 true check_00011100 check_00011101

private def box_0001111 : RayRectangle := box_000111.half false true

private def pw345 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (1355443/33554432:ℚ) (61814089835,61814089841) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (32198989/33554432:ℚ) (9367356244490,9367356244497) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (22326963/33554432:ℚ) (5243098970495,5243098970521) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (11227469/33554432:ℚ) (1763603722894,1763603722917) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw143,pw345,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (1638957/16777216:ℚ) (250580012581,250580012590) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (15138259/16777216:ℚ) (8496518163444,8496518163457) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (10027565/16777216:ℚ) (4423053494519,4423053494546) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (6749651/16777216:ℚ) (2361808504122,2361808504148) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw226,pw345,![pw350,pw351,pw352,pw353]⟩

private def gap47Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap47 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw354 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0001111 : Fin 3 → ℚ := ![(174681/2097152:ℚ), (2904709/8388608:ℚ), (-862401/2097152:ℚ)]

private def mixed_0001111 : ℚ := (3563/262144:ℚ)

private def form_0001111 : CornerBilinear := cornerBilinearOf 1 shift_0001111 mixed_0001111

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111) (cross:=mixed_0001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111) (ps:=profiles) box_0001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt66 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw354,pw54,pw64,pw177] (by decide +kernel) (gx:=gap33Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 false check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def pw355 := cornerPower qLo qHi (2458055/33554432:ℚ) (158787630993,158787631000) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (36012487/33554432:ℚ) (11185707458485,11185707458496) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (31096377/33554432:ℚ) (8864059906025,8864059906035) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw345,![pw355,pw356,pw357,pw355]⟩

private def pw358 := cornerPower qLo qHi (204733/33554432:ℚ) (3090311150,3090311153) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (37544003/33554432:ℚ) (11948995704655,11948995704673) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (29564861/33554432:ℚ) (8182164225975,8182164225989) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw78,![pw358,pw359,pw360,pw358]⟩

private def pw361 := cornerPower qLo qHi (190597/8388608:ℚ) (24831165062,24831165066) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (8579205/8388608:ℚ) (10362503951370,10362503951375) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (7149435/8388608:ℚ) (7762020594305,7762020594321) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1239173/8388608:ℚ) (482610516880,482610516893) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw3,pw345,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (906903/16777216:ℚ) (98084506552,98084506558) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (17967465/16777216:ℚ) (11147550248736,11147550248747) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (13489815/16777216:ℚ) (7077534854218,7077534854238) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1190249/16777216:ℚ) (150920420903,150920420911) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw78,![pw365,pw366,pw367,pw368]⟩

private def gap48Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap48 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw369 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_00100000 : Fin 3 → ℚ := ![(401485/2097152:ℚ), (5669935/16777216:ℚ), (31779/524288:ℚ)]

private def mixed_00100000 : ℚ := (43297/131072:ℚ)

private def form_00100000 : CornerBilinear := cornerBilinearOf 1 shift_00100000 mixed_00100000

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100000) (cross:=mixed_00100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100000) (ps:=profiles) box_00100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw248,pw16,pw354] (by decide +kernel) (gx:=gap1Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_00100001 : RayRectangle := box_0010000.half false true

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_omitted (r:=box_00100001) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def pw370 := cornerPower qLo qHi (3235623/33554432:ℚ) (245475304137,245475304146) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (38707417/33554432:ℚ) (12541165187919,12541165187941) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (28401447/33554432:ℚ) (7677746654839,7677746654856) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw247,![pw370,pw371,pw372,pw370]⟩

private def pw373 := cornerPower qLo qHi (1835777/16777216:ℚ) (299922866475,299922866485) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (17038591/16777216:ℚ) (10248046632794,10248046632799) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (12321537/16777216:ℚ) (6130950862741,6130950862764) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (2358527/16777216:ℚ) (446155928497,446155928510) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw55,pw78,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (7161463/33554432:ℚ) (864747573486,864747573504) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (34781577/33554432:ℚ) (10585818130252,10585818130259) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (23938679/33554432:ℚ) (5855523230520,5855523230544) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (1227145/33554432:ℚ) (52800772445,52800772450) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw55,pw247,![pw377,pw378,pw379,pw380]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw343.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw343 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw381 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0010001 : Fin 3 → ℚ := ![(593251/2097152:ℚ), (7572165/16777216:ℚ), (-1384907/1048576:ℚ)]

private def mixed_0010001 : ℚ := (-459019/524288:ℚ)

private def form_0010001 : CornerBilinear := cornerBilinearOf 1 shift_0010001 mixed_0010001

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010001) (cross:=mixed_0010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010001) (ps:=profiles) box_0010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw344,pw381,pw43,pw354] (by decide +kernel) (gx:=gap9Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw382 := cornerPower qLo qHi (10234489/33554432:ℚ) (1522862276899,1522862276921) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (40097159/33554432:ℚ) (13262291856818,13262291856846) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (27011705/33554432:ℚ) (7090875677931,7090875677950) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw226,![pw382,pw383,pw384,pw382]⟩

private def pw385 := cornerPower qLo qHi (14449361/33554432:ℚ) (2630632853753,2630632853779) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (35882287/33554432:ℚ) (11121677885655,11121677885666) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (22837969/33554432:ℚ) (5434565057102,5434565057127) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (6060753/33554432:ℚ) (663772001580,663772001595) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw55,pw226,![pw385,pw386,pw387,pw388]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw322.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw322 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw389 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_001001 : Fin 3 → ℚ := ![(69687/524288:ℚ), (5993227/16777216:ℚ), (-1980345/2097152:ℚ)]

private def mixed_001001 : ℚ := (-36129/131072:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt79 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw275,pw389,pw18,pw313] (by decide +kernel) (gx:=gap9Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_omitted (r:=box_0010100) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(123456790122,123456790128),
    (0,0),
    (2962962962958,2962962963027)⟩,⟨(1582545579396,1582545579418),
    (6666666666663,6666666666715),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010101 : RayRectangle := box_001010.half true true

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_omitted (r:=box_0010101) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 true check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw390 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw390,pw391,pw390,pw390]⟩

private def pw392 := cornerPower qLo qHi (3704917/4194304:ℚ) (8214856234278,8214856234292) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (4683691/4194304:ℚ) (11911449311955,11911449311972) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (2656341/4194304:ℚ) (4848209225857,4848209225884) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw392,pw393,pw394,pw394]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw235.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw395 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(331225/4194304:ℚ), (5928593/16777216:ℚ), (-3928373/4194304:ℚ)]

private def mixed_00110 : ℚ := (-351793/2097152:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw395,pw42,pw64] (by decide +kernel) (gx:=gap9Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_omitted (r:=box_00111) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw396 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw247,pw0,![pw396,pw396,pw397,pw398]⟩

private def pw399 := cornerPower qLo qHi (5289775/33554432:ℚ) (535013165984,535013165998) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (22066991/33554432:ℚ) (5146667229604,5146667229630) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (19876049/33554432:ℚ) (4360618500260,4360618500287) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (30455599/33554432:ℚ) (8576309111571,8576309111582) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw247,pw226,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(-152391/1048576:ℚ), (2510791/16777216:ℚ), (-6709749/8388608:ℚ)]

private def mixed_01000 : ℚ := (-346025/2097152:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw42,pw95,pw403] (by decide +kernel) (gx:=gap45Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw404 := cornerPower qLo qHi (466827/2097152:ℚ) (924385806639,924385806657) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (1630325/2097152:ℚ) (6709270215732,6709270215753) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (991115/2097152:ℚ) (3048494516931,3048494516958) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1106037/2097152:ℚ) (3627454034473,3627454034501) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw247,pw345,![pw404,pw405,pw406,pw407]⟩

private def gap52Cap : ℚ := 4*(pw247.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw247 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01001 : Fin 3 → ℚ := ![(1493/2097152:ℚ), (2558333/8388608:ℚ), (-2051937/4194304:ℚ)]

private def mixed_01001 : ℚ := (266525/2097152:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt71 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw313,pw43,pw94,pw16] (by decide +kernel) (gx:=gap45Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw408 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw345,pw0,![pw408,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (12245421/33554432:ℚ) (2023676952881,2023676952905) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (21309011/33554432:ℚ) (4869301166327,4869301166354) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw345,pw345,![pw411,pw412,pw411,pw412]⟩

private def gap53Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap53 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw413 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-581885/4194304:ℚ), (4531795/16777216:ℚ), (-2852623/4194304:ℚ)]

private def mixed_0101 : ℚ := (-676369/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw95,pw127,pw413] (by decide +kernel) (gx:=gap47Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw414 := cornerPower qLo qHi (5214107/16777216:ℚ) (1568802240637,1568802240660) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (15757413/16777216:ℚ) (9053855966329,9053855966338) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (9408411/16777216:ℚ) (3998081936535,3998081936562) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (3174501/16777216:ℚ) (714499115844,714499115860) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw226,pw247,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower qLo qHi (14908305/33554432:ℚ) (2764288965969,2764288965996) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (27034735/33554432:ℚ) (7100460169401,7100460169420) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (10257519/33554432:ℚ) (1528297195492,1528297195514) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw247,pw247,![pw418,pw419,pw418,pw420]⟩

private def gap54Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap54 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011000 : Fin 3 → ℚ := ![(1493/2097152:ℚ), (2558333/8388608:ℚ), (-1766771/2097152:ℚ)]

private def mixed_011000 : ℚ := (-288773/1048576:ℚ)

private def form_011000 : CornerBilinear := cornerBilinearOf 1 shift_011000 mixed_011000

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011000) (cross:=mixed_011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011000) (ps:=profiles) box_011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw265,pw54,pw152,pw225] (by decide +kernel) (gx:=gap45Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_011001 : RayRectangle := box_01100.half true true

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_omitted (r:=box_011001) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(1111111111109,1111111111128),
    (6666666666663,6666666666715),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw421 := cornerPower qLo qHi (11214219/16777216:ℚ) (5280918230138,5280918230163) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (13951605/16777216:ℚ) (7465369034621,7465369034639) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (7019915/16777216:ℚ) (2513443586672,2513443586699) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1368693/16777216:ℚ) (188323649957,188323649965) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw247,pw226,![pw421,pw422,pw423,pw424]⟩

private def pw425 := cornerPower qLo qHi (13562873/16777216:ℚ) (7138383324613,7138383324632) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (11602951/16777216:ℚ) (5573987324126,5573987324151) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (5174265/16777216:ℚ) (1549844976565,1549844976588) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (3214343/16777216:ℚ) (728764218606,728764218622) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw345,pw226,![pw425,pw426,pw427,pw428]⟩

private def gap55Cap : ℚ := 4*(pw247.cert.values.hi)

private theorem gap55 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_uniform pw247 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-581885/4194304:ℚ), (4531795/16777216:ℚ), (-6491717/8388608:ℚ)]

private def mixed_01110 : ℚ := (78881/2097152:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt90 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw65,pw235,pw127] (by decide +kernel) (gx:=gap47Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw429 := cornerPower qLo qHi (1333703/1048576:ℚ) (14640770680147,14640770680188) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (763449/1048576:ℚ) (6047288025590,6047288025613) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (285127/1048576:ℚ) (1269422295634,1269422295654) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw345,pw0,![pw429,pw430,pw431,pw431]⟩

private def pw432 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw432,pw432,pw432,pw433]⟩

private def pw434 := cornerPower qLo qHi (65507159/33554432:ℚ) (28873086969316,28873086969525) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (1601705/33554432:ℚ) (80537709996,80537710002) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw434,pw435,pw435,pw435]⟩

private def gap56Cap : ℚ := 4*(pw226.cert.values.hi)

private theorem gap56 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_uniform pw226 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap57 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw436 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw437 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(-5242523/33554432:ℚ), (6818223/33554432:ℚ), (-25066351/33554432:ℚ)]

private def mixed_1 : ℚ := (-6860371/33554432:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt92 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw436,pw64,pw225,pw437] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10011011Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (17/40:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1683/4000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(289/3168:ℚ), (437/1056:ℚ), (49/99:ℚ), (0:ℚ)], ![(289/3200:ℚ), (1311/3200:ℚ), (49/100:ℚ), (1/100:ℚ)], ![(317/3960:ℚ), (17/40:ℚ), (49/99:ℚ), (0:ℚ)], ![(317/4000:ℚ), (1683/4000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3972640069/8388608000:ℚ), (697009273/1677721600:ℚ), (465460783/4194304000:ℚ)], ![(7663/15840:ℚ), (17/40:ℚ), (289/3168:ℚ)], ![(496492903/1048576000:ℚ), (1789220273/4194304000:ℚ), (83822423/838860800:ℚ)], ![(49/99:ℚ), (437/1056:ℚ), (289/3168:ℚ)], ![(812941409/1677721600:ℚ), (8714179/20971520:ℚ), (167645871/1677721600:ℚ)], ![(49/99:ℚ), (17/40:ℚ), (317/3960:ℚ)], ![(25398609/52428800:ℚ), (894816149/2097152000:ℚ), (186391491/2097152000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10011011Ray1.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

